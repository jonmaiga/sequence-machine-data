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
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A246000: Number of length 5+2 0..n arrays with no pair in any consecutive three terms totalling exactly n.

The programs for A246000, there is no canonical definition to state claims against.
-/

/-! ## A246000.P14047146706003855268

`A245995(A167499(n+3))`
-/

namespace A246000.P14047146706003855268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245995 (A167499 (n + 3)).toNat

end

end A246000.P14047146706003855268

/-!
# A246001: Number of length 6+2 0..n arrays with no pair in any consecutive three terms totalling exactly n.

The programs for A246001, there is no canonical definition to state claims against.
-/

/-! ## A246001.P11027925420684272591

`A245995(A167499(n+4)+1)`
-/

namespace A246001.P11027925420684272591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245995 (A167499 (n + 4) + 1).toNat

end

end A246001.P11027925420684272591

/-!
# A246002: Number of length 7+2 0..n arrays with no pair in any consecutive three terms totalling exactly n.

The programs for A246002, there is no canonical definition to state claims against.
-/

/-! ## A246002.P17250307514512726873

`A245995(A167487(n+5))`
-/

namespace A246002.P17250307514512726873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245995 (A167487 (n + 5)).toNat

end

end A246002.P17250307514512726873

/-!
# A246003: Floor(m^n/n) with n >= m >= 1.

The programs for A246003, there is no canonical definition to state claims against.
-/

/-! ## A246003.P17150477240380876280

`floor((1-C(∑[char[∑[n]]], 2)+n)^∑[char[∑[n]]]/∑[char[∑[n]]])`
-/

namespace A246003.P17150477240380876280
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def f9 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f9 j

open Classical in
def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f8 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)) ^ (∑ j ∈ Finset.range (n + 1), f4 j) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f7 j : ℕ) : ℚ)⌋

end

end A246003.P17150477240380876280

/-! ## A246003.P10341845525789554495

`floor(A089072(n+1)/∑[char[∑[n]]])`
-/

namespace A246003.P10341845525789554495
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A089072 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)⌋

end

end A246003.P10341845525789554495

/-! ## A246003.P12276466585891375014

`floor(A076014(A014132(n+1))/A002024(n+1))`
-/

namespace A246003.P12276466585891375014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A076014 (A014132 (n + 1)).toNat : ℚ) / (A002024 (n + 1) : ℚ)⌋

end

end A246003.P12276466585891375014

/-! ## A246003.P3895669355540655414

`floor(A095887(A038722(n+1))/A002024(n+1))`
-/

namespace A246003.P3895669355540655414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A095887 (A038722 (n + 1)).toNat : ℚ) / (A002024 (n + 1) : ℚ)⌋

end

end A246003.P3895669355540655414

/-! ## A246003.P11768162653364092714

`floor(A095887(A061579(n)+1)/A002024(n+1))`
-/

namespace A246003.P11768162653364092714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A095887 (A061579 n + 1).toNat : ℚ) / (A002024 (n + 1) : ℚ)⌋

end

end A246003.P11768162653364092714

/-!
# A246004: The duodecimal period of 1/n, or 0 if 1/n terminates.

The programs for A246004, there is no canonical definition to state claims against.
-/

/-! ## A246004.P18428125323286551676

`A054712(A065330(n+1))-A065333(n+1)`
-/

namespace A246004.P18428125323286551676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054712 (A065330 (n + 1)).toNat - A065333 (n + 1)

end

end A246004.P18428125323286551676

/-! ## A246004.P5644010933551963854

`C(A054712(A065330(2*(n+1))), A065333(n+1)+1)`
-/

namespace A246004.P5644010933551963854
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A054712 (A065330 (2 * (n + 1))).toNat).toNat (A065333 (n + 1) + 1).toNat

end

end A246004.P5644010933551963854

/-! ## A246004.P15244671962651671482

`A347440(A175289(n+1))`
-/

namespace A246004.P15244671962651671482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347440 (A175289 (n + 1)).toNat

end

end A246004.P15244671962651671482

/-! ## A246004.P4797957427709588394

`A099313(A029635(A065330((n+1)²)))`
-/

namespace A246004.P4797957427709588394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099313 (A029635 (A065330 ((n + 1) ^ 2)).toNat).toNat

end

end A246004.P4797957427709588394

/-!
# A246005: Least k such that ((2n+1)^k-1)/(2*n) is prime, or 0 if no such k exists.

The programs for A246005, there is no canonical definition to state claims against.
-/

/-! ## A246005.P13985210713945003160

`A084740(2*(n+1)+1)`
-/

namespace A246005.P13985210713945003160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084740 (2 * (n + 1) + 1)

end

end A246005.P13985210713945003160

/-! ## A246005.P10261402234612387024

`A128164(2*n+3)`
-/

namespace A246005.P10261402234612387024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128164 (2 * n + 3)

end

end A246005.P10261402234612387024

/-! ## A246005.P18316737090163592591

`A360738(2*n+3)+1`
-/

namespace A246005.P18316737090163592591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360738 (2 * n + 3) + 1

end

end A246005.P18316737090163592591

/-! ## A246005.P1263038632292456577

`A247093(A130883(n+1))`
-/

namespace A246005.P1263038632292456577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247093 (A130883 (n + 1)).toNat

end

end A246005.P1263038632292456577

/-!
# A246006: a(2n) = numerator of |Bernoulli(2n)|, a(2n+1) = Euler(2n).

The programs for A246006, there is no canonical definition to state claims against.
-/

/-! ## A246006.P5724626561308140032

`gcd(A027641(n), A104035(A161680(n)))`
-/

namespace A246006.P5724626561308140032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027641 n) (A104035 (A161680 n).toNat)

end

end A246006.P5724626561308140032

/-! ## A246006.P10311877963474247301

`A193472(n)/A336898(A093178(n))`
-/

namespace A246006.P10311877963474247301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193472 n : ℚ) / (A336898 (A093178 n).toNat : ℚ)

end

end A246006.P10311877963474247301

/-! ## A246006.P13450549237387993297

`A193472(n)/gcd(n, A193472(A029579(n)))`
-/

namespace A246006.P13450549237387993297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193472 n : ℚ) / (Int.gcd (n : ℤ) (A193472 (A029579 n).toNat) : ℚ)

end

end A246006.P13450549237387993297

/-! ## A246006.P11963798885639045599

`A193472(n)/gcd(A093178(n), A131135(n))`
-/

namespace A246006.P11963798885639045599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193472 n : ℚ) / (Int.gcd (A093178 n) (A131135 n) : ℚ)

end

end A246006.P11963798885639045599

/-! ## A246006.P3135112954110696354

`A193472(n)/gcd(A126869(n), A336898(n))`
-/

namespace A246006.P3135112954110696354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193472 n : ℚ) / (Int.gcd (A126869 n) (A336898 n) : ℚ)

end

end A246006.P3135112954110696354

/-!
# A246008: Let pal(k) denote the k-th palindrome, A002113(k), and let a(0)=0 and a(1)=1. For n >= 2, if a(n-1) = pal(k), then a(n) = pal(k+i), where i = a(n-1)-a(n-2).

The programs for A246008, there is no canonical definition to state claims against.
-/

/-! ## A246008.P2644371033341413556

`record[A002113(T(n-1,k)+2)]` with `a(0)=0, a(1)=1`
-/

namespace A246008.P2644371033341413556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A002113 (SequenceMachineLib.triUp f1 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246008.P2644371033341413556

/-! ## A246008.P15212200968457392626

`record[A002113(T(n-1,k-1)+2)]` with `a(0)=0, a(1)=1`
-/

namespace A246008.P15212200968457392626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A002113 (SequenceMachineLib.triUpLeft f1 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246008.P15212200968457392626

/-! ## A246008.P9398952854553434187

`A002113(2+a(n-1))` with `a(0)=0`
-/

namespace A246008.P9398952854553434187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A002113 (2 + a (n - 1)).toNat

end

end A246008.P9398952854553434187

/-! ## A246008.P4125865675698130115

`record[A002113(2+T(n,k-1))]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A246008.P4125865675698130115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  A002113 (2 + SequenceMachineLib.triLeft f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246008.P4125865675698130115

/-! ## A246008.P5203438837408299910

`sqrt(A014186(2+a(n-1)))` with `a(0)=0`
-/

namespace A246008.P5203438837408299910
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  Real.sqrt (A014186 (SequenceMachineLib.roundAway (2 + a (n - 1))).toNat : ℝ)

end

end A246008.P5203438837408299910

/-!
# A246009: Length of Collatz cycles '3*n + 1' of prime numbers.

The programs for A246009, there is no canonical definition to state claims against.
-/

/-! ## A246009.P12159440456972411045

`A070975(n+1)+1`
-/

namespace A246009.P12159440456972411045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070975 (n + 1) + 1

end

end A246009.P12159440456972411045

/-! ## A246009.P7214443196198188102

`A006577(A000040(n+1))+1`
-/

namespace A246009.P7214443196198188102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (A000040 (n + 1)).toNat + 1

end

end A246009.P7214443196198188102

/-! ## A246009.P4666797411423926526

`A020725(A070975(1+n))`
-/

namespace A246009.P4666797411423926526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A070975 (1 + n)).toNat

end

end A246009.P4666797411423926526

/-! ## A246009.P2422858396990174751

`A008908(Δ[A007504(n)])`
-/

namespace A246009.P2422858396990174751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (f1 (n + 1) - f1 n).toNat

end

end A246009.P2422858396990174751

/-! ## A246009.P18157617501485377312

`A006577(Δ[A007504(n)])+1`
-/

namespace A246009.P18157617501485377312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (f1 (n + 1) - f1 n).toNat + 1

end

end A246009.P18157617501485377312

/-! ## A246009.P11670852754848166565

`A006577(eq[1, A003415(n)])+1`
-/

namespace A246009.P11670852754848166565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A246009.P11670852754848166565

/-! ## A246009.P2790921587378160439

`A006577(eq[1, A018783(n)])+1`
-/

namespace A246009.P2790921587378160439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A246009.P2790921587378160439

/-! ## A246009.P5328595536218123271

`A006577(record[A006530(n+2)])+1`
-/

namespace A246009.P5328595536218123271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A246009.P5328595536218123271

/-! ## A246009.P6377658257929714747

`A006577(record[A014963(n+2)])+1`
-/

namespace A246009.P6377658257929714747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A246009.P6377658257929714747

/-! ## A246009.P17001316349060347855

`A006577(record[A020639(n+2)])+1`
-/

namespace A246009.P17001316349060347855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A246009.P17001316349060347855

/-! ## A246009.P3112709474353259201

`A006577(p?[A206074(n+1)])+1`
-/

namespace A246009.P3112709474353259201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206074 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat + 1

end

end A246009.P3112709474353259201

/-! ## A246009.P9711761734330032941

`A006577(A100484(n+1))`
-/

namespace A246009.P9711761734330032941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (A100484 (n + 1)).toNat

end

end A246009.P9711761734330032941

/-! ## A246009.P7366636436956652518

`A344276(A138636(n+1))`
-/

namespace A246009.P7366636436956652518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344276 (A138636 (n + 1)).toNat

end

end A246009.P7366636436956652518

/-!
# A246010: a(n) = floor(5*prime(n)^2 / 4).

The programs for A246010, the canonical program `A246010.P7327113027764823615` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246010 has offset 1).

The definition of A246010 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(5*A000040(n+1)²/4)` (program `A246010.P7327113027764823615`, by `A246010.P7327113027764823615.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A246010.P7327113027764823615

`floor(5*A000040(n+1)²/4)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A246010

/-- `floor(5*A000040(n+1)²/4)` -/
def P7327113027764823615.Spec : Prop :=
  ∀ n, P7327113027764823615.a n = A246010 (n + 1)

theorem P7327113027764823615.correct : P7327113027764823615.Spec := by
  intro n
  simp only [A246010, Nat.add_sub_cancel]

end A246010

/-! ## A246010.P11055632082061828004

`A032527(A000040(n+1))`
-/

namespace A246010.P11055632082061828004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 (A000040 (n + 1)).toNat

end

end A246010.P11055632082061828004

namespace A246010

/-- `A032527(A000040(n+1))` -/
def P11055632082061828004.Spec : Prop :=
  ∀ n, P11055632082061828004.a n = A246010 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11055632082061828004.correct : P11055632082061828004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246010] [A246010.P11055632082061828004.a, A246010.P7327113027764823615.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032527, A032527.P1214835893418776109.a]

end A246010

/-! ## A246010.P1530977333379097358

`floor(5*A001248(1+n)/4)`
-/

namespace A246010.P1530977333379097358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 * A001248 (1 + n) : ℚ) / 4⌋

end

end A246010.P1530977333379097358

namespace A246010

/-- `floor(5*A001248(1+n)/4)` -/
def P1530977333379097358.Spec : Prop :=
  ∀ n, P1530977333379097358.a n = A246010 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1530977333379097358.correct : P1530977333379097358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246010] [A246010.P1530977333379097358.a, A246010.P7327113027764823615.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A246010

/-! ## A246010.P3567491595271068709

`floor(5*(A000040(n+1)/2)²)`
-/

namespace A246010.P3567491595271068709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * ((A000040 (n + 1) : ℚ) / 2) ^ 2⌋

end

end A246010.P3567491595271068709

namespace A246010

/-- `floor(5*(A000040(n+1)/2)²)` -/
def P3567491595271068709.Spec : Prop :=
  ∀ n, P3567491595271068709.a n = A246010 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3567491595271068709.correct : P3567491595271068709.Spec := by
  intro n
  simp only [A246010, Nat.add_sub_cancel, A246010.P3567491595271068709.a, A246010.P7327113027764823615.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A246010

/-! ## A246010.P2623929774112285470

`floor(5/(2*(n+1)/A033286(n+1))²)`
-/

namespace A246010.P2623929774112285470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 / ((2 * (n + 1) : ℚ) / (A033286 (n + 1) : ℚ)) ^ 2⌋

end

end A246010.P2623929774112285470

namespace A246010

/-- `floor(5/(2*(n+1)/A033286(n+1))²)` -/
def P2623929774112285470.Spec : Prop :=
  ∀ n, P2623929774112285470.a n = A246010 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2623929774112285470.correct : P2623929774112285470.Spec := by
  intro n
  simp only [A246010, Nat.add_sub_cancel, A246010.P2623929774112285470.a, A246010.P7327113027764823615.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A033286, A033286.P2794343547372572705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A246010

/-! ## A246010.P14280683601304663830

`A001248(n+1)+floor((A000040(n+1)/2)²)`
-/

namespace A246010.P14280683601304663830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + ⌊((A000040 (n + 1) : ℚ) / 2) ^ 2⌋

end

end A246010.P14280683601304663830

namespace A246010

/-- `A001248(n+1)+floor((A000040(n+1)/2)²)` -/
def P14280683601304663830.Spec : Prop :=
  ∀ n, P14280683601304663830.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P3756759741546040103

`round(10/8*record[A006530(n+2)²])`
-/

namespace A246010.P3756759741546040103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((10 : ℚ) / 8 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ))

end

end A246010.P3756759741546040103

namespace A246010

/-- `round(10/8*record[A006530(n+2)²])` -/
def P3756759741546040103.Spec : Prop :=
  ∀ n, P3756759741546040103.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P12876988221484859091

`A032527(Δ[A007504(n)])`
-/

namespace A246010.P12876988221484859091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 (f1 (n + 1) - f1 n).toNat

end

end A246010.P12876988221484859091

namespace A246010

/-- `A032527(Δ[A007504(n)])` -/
def P12876988221484859091.Spec : Prop :=
  ∀ n, P12876988221484859091.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P2094156411015313280

`A032526(record[A006530(n+2)])/2`
-/

namespace A246010.P2094156411015313280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032526 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / 2

end

end A246010.P2094156411015313280

namespace A246010

/-- `A032526(record[A006530(n+2)])/2` -/
def P2094156411015313280.Spec : Prop :=
  ∀ n, P2094156411015313280.a n = (A246010 (n + 1) : ℚ)

end A246010

/-! ## A246010.P16570651887819202937

`A002620(A000040(n+1))+A001248(n+1)`
-/

namespace A246010.P16570651887819202937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A000040 (n + 1)).toNat + A001248 (n + 1)

end

end A246010.P16570651887819202937

namespace A246010

/-- `A002620(A000040(n+1))+A001248(n+1)` -/
def P16570651887819202937.Spec : Prop :=
  ∀ n, P16570651887819202937.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P11433770497565843697

`A115006(A000040(n+1)-1)+A000040(n+1)`
-/

namespace A246010.P11433770497565843697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115006 (A000040 (n + 1) - 1).toNat + A000040 (n + 1)

end

end A246010.P11433770497565843697

namespace A246010

/-- `A115006(A000040(n+1)-1)+A000040(n+1)` -/
def P11433770497565843697.Spec : Prop :=
  ∀ n, P11433770497565843697.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P12216433599467935157

`A249547(A000040(n+1))-(A006093(n+1)+1)`
-/

namespace A246010.P12216433599467935157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249547 (A000040 (n + 1)).toNat - (A006093 (n + 1) + 1)

end

end A246010.P12216433599467935157

namespace A246010

/-- `A249547(A000040(n+1))-(A006093(n+1)+1)` -/
def P12216433599467935157.Spec : Prop :=
  ∀ n, P12216433599467935157.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P8154436382724214687

`record[A173151(2*n+1)+A006530(n+2)²]`
-/

namespace A246010.P8154436382724214687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173151 (2 * n + 1) + A006530 (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246010.P8154436382724214687

namespace A246010

/-- `record[A173151(2*n+1)+A006530(n+2)²]` -/
def P8154436382724214687.Spec : Prop :=
  ∀ n, P8154436382724214687.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P3124811186057592994

`A213032(A001748(n+1))`
-/

namespace A246010.P3124811186057592994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213032 (A001748 (n + 1)).toNat

end

end A246010.P3124811186057592994

namespace A246010

/-- `A213032(A001748(n+1))` -/
def P3124811186057592994.Spec : Prop :=
  ∀ n, P3124811186057592994.a n = A246010 (n + 1)

end A246010

/-! ## A246010.P3461290613785400206

`A393095(A112773(n+2))`
-/

namespace A246010.P3461290613785400206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393095 (A112773 (n + 2)).toNat

end

end A246010.P3461290613785400206

namespace A246010

/-- `A393095(A112773(n+2))` -/
def P3461290613785400206.Spec : Prop :=
  ∀ n, P3461290613785400206.a n = A246010 (n + 1)

end A246010

/-!
# A246011: a(n) = Product_{i in row n of A245562} Lucas(i+1), where Lucas = A000204.

The programs for A246011, the canonical program `A246011.P12445954813942402533` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246011 has offset 0).

The definition of A246011 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246011.P12445954813942402533

`∏{e}[A278222(n), A000204(#+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A246011

/-- `∏{e}[A278222(n), A000204(#+1)]` -/
def P12445954813942402533.Spec : Prop :=
  ∀ n, P12445954813942402533.a n = A246011 n

theorem P12445954813942402533.correct : P12445954813942402533.Spec := by
  intro n
  simp only [A246011]

end A246011

/-! ## A246011.P6211622197986689591

`∏{e}[A286601(A193231(n)), A000032(#+1)]`
-/

namespace A246011.P6211622197986689591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286601 (A193231 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000032 (Nat.factorization (f1 n).natAbs p + 1)

end

end A246011.P6211622197986689591

namespace A246011

/-- `∏{e}[A286601(A193231(n)), A000032(#+1)]` -/
def P6211622197986689591.Spec : Prop :=
  ∀ n, P6211622197986689591.a n = A246011 n

end A246011

/-! ## A246011.P1222004348800890188

`A351348(A278222(n))`
-/

namespace A246011.P1222004348800890188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351348 (A278222 n).toNat

end

end A246011.P1222004348800890188

namespace A246011

/-- `A351348(A278222(n))` -/
def P1222004348800890188.Spec : Prop :=
  ∀ n, P1222004348800890188.a n = A246011 n

end A246011

/-! ## A246011.P2641746642486835011

`∏{e}[A005940(n+1), A000032(#+1)]`
-/

namespace A246011.P2641746642486835011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000032 (Nat.factorization (f1 n).natAbs p + 1)

end

end A246011.P2641746642486835011

namespace A246011

/-- `∏{e}[A005940(n+1), A000032(#+1)]` -/
def P2641746642486835011.Spec : Prop :=
  ∀ n, P2641746642486835011.a n = A246011 n

end A246011

/-! ## A246011.P16649691153944573104

`∏{e}[A250246(A252753(n)), A000032(#+1)]`
-/

namespace A246011.P16649691153944573104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A252753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000032 (Nat.factorization (f1 n).natAbs p + 1)

end

end A246011.P16649691153944573104

namespace A246011

/-- `∏{e}[A250246(A252753(n)), A000032(#+1)]` -/
def P16649691153944573104.Spec : Prop :=
  ∀ n, P16649691153944573104.a n = A246011 n

end A246011

/-! ## A246011.P7338183851236406372

`∏{e}[A332815(n), A000032(#+1)]`
-/

namespace A246011.P7338183851236406372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000032 (Nat.factorization (f1 n).natAbs p + 1)

end

end A246011.P7338183851236406372

namespace A246011

/-- `∏{e}[A332815(n), A000032(#+1)]` -/
def P7338183851236406372.Spec : Prop :=
  ∀ n, P7338183851236406372.a n = A246011 n

end A246011

/-! ## A246011.P9692434703592055354

`A245564(A088698(n))/A245564(A048728(n))`
-/

namespace A246011.P9692434703592055354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245564 (A088698 n).toNat : ℚ) / (A245564 (A048728 n).toNat : ℚ)

end

end A246011.P9692434703592055354

namespace A246011

/-- `A245564(A088698(n))/A245564(A048728(n))` -/
def P9692434703592055354.Spec : Prop :=
  ∀ n, P9692434703592055354.a n = (A246011 n : ℚ)

end A246011

/-!
# A246012: Number of permutations of n letters that have all valleys even and all peaks odd.

The programs for A246012, there is no canonical definition to state claims against.
-/

/-! ## A246012.P7057934567508938237

`A246014(n)+A246013(round(acot(n)+n))`
-/

namespace A246012.P7057934567508938237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246014 n + A246013 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A246012.P7057934567508938237

/-! ## A246012.P1139679109906497076

`A246014(n)+A246013(A028310(n))`
-/

namespace A246012.P1139679109906497076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246014 n + A246013 (A028310 n).toNat

end

end A246012.P1139679109906497076

/-! ## A246012.P8960546374306830257

`A246014(n)+A246013(A137735(n²))`
-/

namespace A246012.P8960546374306830257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246014 n + A246013 (A137735 (n ^ 2)).toNat

end

end A246012.P8960546374306830257

/-! ## A246012.P15380729509753544543

`A246014(n)+A246013(A233583(n+1))`
-/

namespace A246012.P15380729509753544543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246014 n + A246013 (A233583 (n + 1)).toNat

end

end A246012.P15380729509753544543

/-! ## A246012.P2485387335405906611

`A151933(n)+A246014(n)+A246013(n)`
-/

namespace A246012.P2485387335405906611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n + (A246014 n + A246013 n)

end

end A246012.P2485387335405906611

/-!
# A246013: Number of permutations of [n] with every alternating run of length less than 3 in which the last alternating run has length 1.

The programs for A246013, there is no canonical definition to state claims against.
-/

/-! ## A246013.P11863539808318545855

`A340764(A006384(n))`
-/

namespace A246013.P11863539808318545855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340764 (A006384 n).toNat

end

end A246013.P11863539808318545855

/-! ## A246013.P13437228961663916514

`A066339(A173324(n)+n)`
-/

namespace A246013.P13437228961663916514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066339 (A173324 n + (n : ℤ)).toNat

end

end A246013.P13437228961663916514

/-! ## A246013.P9049244363387101985

`A066490(A000112(n+1)+1)`
-/

namespace A246013.P9049244363387101985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066490 (A000112 (n + 1) + 1).toNat

end

end A246013.P9049244363387101985

/-!
# A246014: Number of permutations of [n] with every alternating run of length less than 3 in which the last alternating run has length 2.

The programs for A246014, there is no canonical definition to state claims against.
-/

/-! ## A246014.P6031938679837365191

`A246012(n)-A246013(A028310(n))`
-/

namespace A246014.P6031938679837365191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246012 n - A246013 (A028310 n).toNat

end

end A246014.P6031938679837365191

/-! ## A246014.P7629734026412961332

`A246012(n)-A246013(A137735(n²))`
-/

namespace A246014.P7629734026412961332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246012 n - A246013 (A137735 (n ^ 2)).toNat

end

end A246014.P7629734026412961332

/-! ## A246014.P17702637094845813691

`A246012(n)-A246013(A233583(n+1))`
-/

namespace A246014.P17702637094845813691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246012 n - A246013 (A233583 (n + 1)).toNat

end

end A246014.P17702637094845813691

/-! ## A246014.P13337217131729444165

`A246012(n)-A246013(A000038(n)+n)`
-/

namespace A246014.P13337217131729444165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246012 n - A246013 (A000038 n + (n : ℤ)).toNat

end

end A246014.P13337217131729444165

/-! ## A246014.P6996581802537846582

`A246012(n)-A246013(A151933(n)+n)`
-/

namespace A246014.P6996581802537846582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246012 n - A246013 (A151933 n + (n : ℤ)).toNat

end

end A246014.P6996581802537846582

/-! ## A246014.P4584195739913594078

`(A246012(n)-A246013(n))%A246012(n)`
-/

namespace A246014.P4584195739913594078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A246012 n - A246013 n) (A246012 n)

end

end A246014.P4584195739913594078

/-!
# A246016: a(n) = (-1)^A055941(n).

The programs for A246016, the canonical program `A246016.P18249855041277099865` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246016 has offset 0).

The definition of A246016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246016.P18249855041277099865

`(-1)^A055941(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A246016

/-- `(-1)^A055941(n)` -/
def P18249855041277099865.Spec : Prop :=
  ∀ n, P18249855041277099865.a n = (A246016 n : ℚ)

end A246016

/-! ## A246016.P6677889162411466068

`1-and(2, ∑[and(n, -n)%3])`
-/

namespace A246016.P6677889162411466068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n : ℤ) (-(n : ℤ))) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A246016.P6677889162411466068

namespace A246016

/-- `1-and(2, ∑[and(n, -n)%3])` -/
def P6677889162411466068.Spec : Prop :=
  ∀ n, P6677889162411466068.a n = A246016 n

end A246016

/-! ## A246016.P791237107967866664

`-∏[-(-1)^val(comp[xor(n, 2*n)], 2)]`
-/

namespace A246016.P791237107967866664
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-1) ^ SequenceMachineLib.valuation (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A246016.P791237107967866664

namespace A246016

/-- `-∏[-(-1)^val(comp[xor(n, 2*n)], 2)]` -/
def P791237107967866664.Spec : Prop :=
  ∀ n, P791237107967866664.a n = A246016 n

end A246016

/-! ## A246016.P4779043336711248670

`-a(comp[xor(n, 2*n)]%(n+2))` with `a(0)=1, a(1)=1`
-/

namespace A246016.P4779043336711248670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  -a (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % (n + 2))

end

end A246016.P4779043336711248670

namespace A246016

/-- `-a(comp[xor(n, 2*n)]%(n+2))` -/
def P4779043336711248670.Spec : Prop :=
  ∀ n, P4779043336711248670.a n = A246016 n

end A246016

/-! ## A246016.P3243824478088014522

`-∏[-cos(π*val(comp[xor(n, 2*n)], 2))]`
-/

namespace A246016.P3243824478088014522
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  -Real.cos (Real.pi * (SequenceMachineLib.valuation (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) 2 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A246016.P3243824478088014522

namespace A246016

/-- `-∏[-cos(π*val(comp[xor(n, 2*n)], 2))]` -/
def P3243824478088014522.Spec : Prop :=
  ∀ n, P3243824478088014522.a n = (A246016 n : ℝ)

end A246016

/-! ## A246016.P3756610802938611139

`1-and(2, (∑[and(n, -n)^log2(3)]+n)/2)`
-/

namespace A246016.P3756610802938611139
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-(n : ℤ)) : ℝ) ^ (Real.logb 2 (3 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (SequenceMachineLib.roundAway ((∑ j ∈ Finset.range (n + 1), f1 j + (n : ℝ)) / 2))

end

end A246016.P3756610802938611139

namespace A246016

/-- `1-and(2, (∑[and(n, -n)^log2(3)]+n)/2)` -/
def P3756610802938611139.Spec : Prop :=
  ∀ n, P3756610802938611139.a n = A246016 n

end A246016

/-! ## A246016.P8112316444656078373

`(-1)^floor(3*(∑[and(n, -n)^log2(3)]+1+n)/4)`
-/

namespace A246016.P8112316444656078373
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-(n : ℤ)) : ℝ) ^ (Real.logb 2 (3 : ℝ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌊3 * ((∑ j ∈ Finset.range (n + 1), f1 j + 1 + (n : ℝ)) / 4)⌋ : ℤ)

end

end A246016.P8112316444656078373

namespace A246016

/-- `(-1)^floor(3*(∑[and(n, -n)^log2(3)]+1+n)/4)` -/
def P8112316444656078373.Spec : Prop :=
  ∀ n, P8112316444656078373.a n = (A246016 n : ℚ)

end A246016

/-! ## A246016.P2110120104279678562

`(-1)^A343030(n)`
-/

namespace A246016.P2110120104279678562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A343030 n : ℤ)

end

end A246016.P2110120104279678562

namespace A246016

/-- `(-1)^A343030(n)` -/
def P2110120104279678562.Spec : Prop :=
  ∀ n, P2110120104279678562.a n = (A246016 n : ℚ)

end A246016

/-! ## A246016.P13851470285941573649

`1-and(2, A033051(n))`
-/

namespace A246016.P13851470285941573649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A033051 n)

end

end A246016.P13851470285941573649

namespace A246016

/-- `1-and(2, A033051(n))` -/
def P13851470285941573649.Spec : Prop :=
  ∀ n, P13851470285941573649.a n = A246016 n

end A246016

/-! ## A246016.P1489959017018808961

`1-and(2, A065359(n))`
-/

namespace A246016.P1489959017018808961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A065359 n)

end

end A246016.P1489959017018808961

namespace A246016

/-- `1-and(2, A065359(n))` -/
def P1489959017018808961.Spec : Prop :=
  ∀ n, P1489959017018808961.a n = A246016 n

end A246016

/-! ## A246016.P15268111060543053204

`1-and(2, A283985(n))`
-/

namespace A246016.P15268111060543053204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A283985 n)

end

end A246016.P15268111060543053204

namespace A246016

/-- `1-and(2, A283985(n))` -/
def P15268111060543053204.Spec : Prop :=
  ∀ n, P15268111060543053204.a n = A246016 n

end A246016

/-! ## A246016.P7560222901491454643

`1-and(2, A005836(n+1))`
-/

namespace A246016.P7560222901491454643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A005836 (n + 1))

end

end A246016.P7560222901491454643

namespace A246016

/-- `1-and(2, A005836(n+1))` -/
def P7560222901491454643.Spec : Prop :=
  ∀ n, P7560222901491454643.a n = A246016 n

end A246016

/-! ## A246016.P6330990304905062997

`1-and(2, A191107(n+1))`
-/

namespace A246016.P6330990304905062997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A191107 (n + 1))

end

end A246016.P6330990304905062997

namespace A246016

/-- `1-and(2, A191107(n+1))` -/
def P6330990304905062997.Spec : Prop :=
  ∀ n, P6330990304905062997.a n = A246016 n

end A246016

/-! ## A246016.P4655748546765439879

`A033999(∑[A268726(n)]-n)`
-/

namespace A246016.P4655748546765439879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A246016.P4655748546765439879

namespace A246016

/-- `A033999(∑[A268726(n)]-n)` -/
def P4655748546765439879.Spec : Prop :=
  ∀ n, P4655748546765439879.a n = A246016 n

end A246016

/-! ## A246016.P10430255666953134682

`A106400(A000225(A343030(n)))`
-/

namespace A246016.P10430255666953134682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A000225 (A343030 n).toNat).toNat

end

end A246016.P10430255666953134682

namespace A246016

/-- `A106400(A000225(A343030(n)))` -/
def P10430255666953134682.Spec : Prop :=
  ∀ n, P10430255666953134682.a n = A246016 n

end A246016

/-! ## A246016.P8912118851795426472

`A033999(n)*A033999(∑[A268726(n)])`
-/

namespace A246016.P8912118851795426472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A033999 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A246016.P8912118851795426472

namespace A246016

/-- `A033999(n)*A033999(∑[A268726(n)])` -/
def P8912118851795426472.Spec : Prop :=
  ∀ n, P8912118851795426472.a n = A246016 n

end A246016

/-! ## A246016.P1125775490092057986

`-a(n-1-char[xor(n, Δ[n²])])` with `a(0)=1, a(1)=1`
-/

namespace A246016.P1125775490092057986
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  -a ((n : ℤ) - 1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat

end

end A246016.P1125775490092057986

namespace A246016

/-- `-a(n-1-char[xor(n, Δ[n²])])` -/
def P1125775490092057986.Spec : Prop :=
  ∀ n, P1125775490092057986.a n = A246016 n

end A246016

/-! ## A246016.P1024243552668213100

`A057077(A197354(n))`
-/

namespace A246016.P1024243552668213100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A197354 n).toNat

end

end A246016.P1024243552668213100

namespace A246016

/-- `A057077(A197354(n))` -/
def P1024243552668213100.Spec : Prop :=
  ∀ n, P1024243552668213100.a n = A246016 n

end A246016

/-! ## A246016.P14602502209860236360

`A020985(A006068(n))`
-/

namespace A246016.P14602502209860236360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A006068 n).toNat

end

end A246016.P14602502209860236360

namespace A246016

/-- `A020985(A006068(n))` -/
def P14602502209860236360.Spec : Prop :=
  ∀ n, P14602502209860236360.a n = A246016 n

end A246016

/-! ## A246016.P7562098621022379889

`A246017(2*n+1)-A246017(2*n)`
-/

namespace A246016.P7562098621022379889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246017 (2 * n + 1) - A246017 (2 * n)

end

end A246016.P7562098621022379889

namespace A246016

/-- `A246017(2*n+1)-A246017(2*n)` -/
def P7562098621022379889.Spec : Prop :=
  ∀ n, P7562098621022379889.a n = A246016 n

end A246016

/-!
# A246017: Partial sums of A246016.

The programs for A246017, the canonical program `A246017.P17242805474643553685` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246017 has offset 0).

The definition of A246017 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246017.P17242805474643553685

`∑[A246016(n)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A246017

/-- `∑[A246016(n)]` -/
def P17242805474643553685.Spec : Prop :=
  ∀ n, P17242805474643553685.a n = A246017 n

theorem P17242805474643553685.correct : P17242805474643553685.Spec := by
  intro n
  simp only [A246017]

end A246017

/-! ## A246017.P5031146431375010831

`∑[(-1)^A055941(n)]`
-/

namespace A246017.P5031146431375010831
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A055941 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P5031146431375010831

namespace A246017

/-- `∑[(-1)^A055941(n)]` -/
def P5031146431375010831.Spec : Prop :=
  ∀ n, P5031146431375010831.a n = (A246017 n : ℚ)

end A246017

/-! ## A246017.P9339544326807417040

`∑[(-1)^A343030(n)]`
-/

namespace A246017.P9339544326807417040
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A343030 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P9339544326807417040

namespace A246017

/-- `∑[(-1)^A343030(n)]` -/
def P9339544326807417040.Spec : Prop :=
  ∀ n, P9339544326807417040.a n = (A246017 n : ℚ)

end A246017

/-! ## A246017.P17239905437508462019

`∑[1-and(2, A065359(n))]`
-/

namespace A246017.P17239905437508462019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A065359 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P17239905437508462019

namespace A246017

/-- `∑[1-and(2, A065359(n))]` -/
def P17239905437508462019.Spec : Prop :=
  ∀ n, P17239905437508462019.a n = A246017 n

end A246017

/-! ## A246017.P17068171659718330836

`∑[1-and(2, A005836(n+1))]`
-/

namespace A246017.P17068171659718330836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A005836 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P17068171659718330836

namespace A246017

/-- `∑[1-and(2, A005836(n+1))]` -/
def P17068171659718330836.Spec : Prop :=
  ∀ n, P17068171659718330836.a n = A246017 n

end A246017

/-! ## A246017.P12919549898556016378

`∑[A033999(∑[A268726(n)]-n)]`
-/

namespace A246017.P12919549898556016378
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P12919549898556016378

namespace A246017

/-- `∑[A033999(∑[A268726(n)]-n)]` -/
def P12919549898556016378.Spec : Prop :=
  ∀ n, P12919549898556016378.a n = A246017 n

end A246017

/-! ## A246017.P1404804568791309945

`∑[(-1)^A083097(n+1)]`
-/

namespace A246017.P1404804568791309945
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A083097 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P1404804568791309945

namespace A246017

/-- `∑[(-1)^A083097(n+1)]` -/
def P1404804568791309945.Spec : Prop :=
  ∀ n, P1404804568791309945.a n = (A246017 n : ℚ)

end A246017

/-! ## A246017.P7213614910294927180

`∑[A020985(A006068(n))]`
-/

namespace A246017.P7213614910294927180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A006068 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P7213614910294927180

namespace A246017

/-- `∑[A020985(A006068(n))]` -/
def P7213614910294927180.Spec : Prop :=
  ∀ n, P7213614910294927180.a n = A246017 n

end A246017

/-! ## A246017.P6298691348504457180

`∑[A020985(A154437(n))]`
-/

namespace A246017.P6298691348504457180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A154437 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P6298691348504457180

namespace A246017

/-- `∑[A020985(A154437(n))]` -/
def P6298691348504457180.Spec : Prop :=
  ∀ n, P6298691348504457180.a n = A246017 n

end A246017

/-! ## A246017.P6217026762366292063

`∑[A106400(A000225(A343029(2*n)))]`
-/

namespace A246017.P6217026762366292063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A000225 (A343029 (2 * n)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P6217026762366292063

namespace A246017

/-- `∑[A106400(A000225(A343029(2*n)))]` -/
def P6217026762366292063.Spec : Prop :=
  ∀ n, P6217026762366292063.a n = A246017 n

end A246017

/-! ## A246017.P15253717391911513452

`ceil(A334236(2*n+1)/2)`
-/

namespace A246017.P15253717391911513452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A334236 (2 * n + 1) : ℚ) / 2⌉

end

end A246017.P15253717391911513452

namespace A246017

/-- `ceil(A334236(2*n+1)/2)` -/
def P15253717391911513452.Spec : Prop :=
  ∀ n, P15253717391911513452.a n = A246017 n

end A246017

/-! ## A246017.P1914921173526602889

`∑[A020985(A268716(n))]`
-/

namespace A246017.P1914921173526602889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A268716 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P1914921173526602889

namespace A246017

/-- `∑[A020985(A268716(n))]` -/
def P1914921173526602889.Spec : Prop :=
  ∀ n, P1914921173526602889.a n = A246017 n

end A246017

/-! ## A246017.P137121391454652753

`∑[A334236(2*n+1)-A334236(2*n)]`
-/

namespace A246017.P137121391454652753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334236 (2 * n + 1) - A334236 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P137121391454652753

namespace A246017

/-- `∑[A334236(2*n+1)-A334236(2*n)]` -/
def P137121391454652753.Spec : Prop :=
  ∀ n, P137121391454652753.a n = A246017 n

end A246017

/-! ## A246017.P13281453387406554624

`∑[A011601(A005940(n+1))]`
-/

namespace A246017.P13281453387406554624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011601 (A005940 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P13281453387406554624

namespace A246017

/-- `∑[A011601(A005940(n+1))]` -/
def P13281453387406554624.Spec : Prop :=
  ∀ n, P13281453387406554624.a n = A246017 n

end A246017

/-! ## A246017.P16912076032520731657

`∑[A034947(A332815(n))]`
-/

namespace A246017.P16912076032520731657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (A332815 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P16912076032520731657

namespace A246017

/-- `∑[A034947(A332815(n))]` -/
def P16912076032520731657.Spec : Prop :=
  ∀ n, P16912076032520731657.a n = A246017 n

end A246017

/-! ## A246017.P13280302138726282981

`∑[A112865(A124108(n))]`
-/

namespace A246017.P13280302138726282981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112865 (A124108 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246017.P13280302138726282981

namespace A246017

/-- `∑[A112865(A124108(n))]` -/
def P13280302138726282981.Spec : Prop :=
  ∀ n, P13280302138726282981.a n = A246017 n

end A246017

/-!
# A246018: Colored Sierksma configurations.

The programs for A246018, there is no canonical definition to state claims against.
-/

/-! ## A246018.P6712298155013806202

`A060656(n)*A318248(n)`
-/

namespace A246018.P6712298155013806202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060656 n * A318248 n

end

end A246018.P6712298155013806202

/-! ## A246018.P8856837273773116815

`A060968(1+A056986(n+1))`
-/

namespace A246018.P8856837273773116815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060968 (1 + A056986 (n + 1)).toNat

end

end A246018.P8856837273773116815

/-! ## A246018.P8344365357787303933

`A000010(a(n-1)*A243655(n))` with `a(0)=1`
-/

namespace A246018.P8344365357787303933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000010 (a (n - 1) * A243655 n).toNat

end

end A246018.P8344365357787303933

/-!
# A246019: Number of palstars of length 2n over an alphabet of size 2.

The programs for A246019, there is no canonical definition to state claims against.
-/

/-! ## A246019.P5838612243206153711

`A330884(2*n+1)/2-A330884(2*n)`
-/

namespace A246019.P5838612243206153711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330884 (2 * n + 1) : ℚ) / 2 - (A330884 (2 * n) : ℚ)

end

end A246019.P5838612243206153711

/-! ## A246019.P15845950828600553408

`A330886(2*n+1)/2-A330886(2*n)`
-/

namespace A246019.P15845950828600553408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330886 (2 * n + 1) : ℚ) / 2 - (A330886 (2 * n) : ℚ)

end

end A246019.P15845950828600553408

/-! ## A246019.P1665502925056814023

`2*A002264(5*a(n-1))` with `a(0)=1`
-/

namespace A246019.P1665502925056814023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A002264 (5 * a (n - 1)).toNat

end

end A246019.P1665502925056814023

/-! ## A246019.P12501274605694689740

`A008611(10*a(n-1))-1` with `a(0)=1`
-/

namespace A246019.P12501274605694689740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008611 (10 * a (n - 1)).toNat - 1

end

end A246019.P12501274605694689740

/-!
# A246020: Number of palstars of length 2n over an alphabet of size 3.

The programs for A246020, there is no canonical definition to state claims against.
-/

/-! ## A246020.P10422808173889726560

`A161392(n+1)+∑[A237664(n)]`
-/

namespace A246020.P10422808173889726560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161392 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246020.P10422808173889726560

/-! ## A246020.P4070378943873285056

`A098180(A265227(3*a(n-1)))` with `a(0)=1`
-/

namespace A246020.P4070378943873285056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098180 (A265227 (3 * a (n - 1)).toNat).toNat

end

end A246020.P4070378943873285056

/-!
# A246021: Number of palstars of length 2n over an alphabet of size 4.

The programs for A246021, there is no canonical definition to state claims against.
-/

/-! ## A246021.P17380924809476820048

`A004526(2*(3^n+5^n+7^n-(2^n+4^n+6^n-1)))`
-/

namespace A246021.P17380924809476820048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (2 * ((3 ^ n + (5 ^ n + 7 ^ n) : ℤ) - ((2 ^ n : ℤ) + ((4 ^ n : ℤ) + ((6 ^ n : ℤ) - 1))))).toNat

end

end A246021.P17380924809476820048

/-!
# A246023: a(n) = A070952(2^n).

The programs for A246023, there is no canonical definition to state claims against.
-/

/-! ## A246023.P3023491796952131351

`A070952(2^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246023.P3023491796952131351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070952 (2 ^ n)

end

end A246023.P3023491796952131351

/-! ## A246023.P8752786338263349981

`A265703(2^n+1)`
-/

namespace A246023.P8752786338263349981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265703 (2 ^ n + 1)

end

end A246023.P8752786338263349981

/-! ## A246023.P13659930536185068366

`A246024(2^n)+2^n`
-/

namespace A246023.P13659930536185068366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246024 (2 ^ n) + (2 ^ n : ℤ)

end

end A246023.P13659930536185068366

/-!
# A246024: A070952(n)-n.

The programs for A246024, there is no canonical definition to state claims against.
-/

/-! ## A246024.P11792031318897660029

`A070952(n)-n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246024.P11792031318897660029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070952 n - (n : ℤ)

end

end A246024.P11792031318897660029

/-! ## A246024.P5570188864189894728

`∑[A151929(n)]-n`
-/

namespace A246024.P5570188864189894728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151929 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A246024.P5570188864189894728

/-! ## A246024.P13751477480997039782

`1+n-A070951(n)`
-/

namespace A246024.P13751477480997039782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - A070951 n

end

end A246024.P13751477480997039782

/-! ## A246024.P5479646035808037877

`A110267(n)-(A265704(n)+n)`
-/

namespace A246024.P5479646035808037877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110267 n - (A265704 n + (n : ℤ))

end

end A246024.P5479646035808037877

/-! ## A246024.P16890618495679599660

`A151929(n)+A265703(n)-n`
-/

namespace A246024.P16890618495679599660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151929 n + (A265703 n - (n : ℤ))

end

end A246024.P16890618495679599660

/-! ## A246024.P13680148899597910722

`A265702(n)-(A265224(n)+n)`
-/

namespace A246024.P13680148899597910722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265702 n - (A265224 n + (n : ℤ))

end

end A246024.P13680148899597910722

/-! ## A246024.P10047580922064837800

`Δ[A265704(n)]-n`
-/

namespace A246024.P10047580922064837800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265704 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n : ℤ)

end

end A246024.P10047580922064837800

/-! ## A246024.P10535613276322504225

`A265703(1+n)-n`
-/

namespace A246024.P10535613276322504225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265703 (1 + n) - (n : ℤ)

end

end A246024.P10535613276322504225

/-! ## A246024.P964684676754354243

`3-A265701(n+1)+n`
-/

namespace A246024.P964684676754354243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A265701 (n + 1) + (n : ℤ)

end

end A246024.P964684676754354243

/-! ## A246024.P11163248248634322143

`A328105(n)-(A110266(n+1)+n)`
-/

namespace A246024.P11163248248634322143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328105 n - (A110266 (n + 1) + (n : ℤ))

end

end A246024.P11163248248634322143

/-!
# A246025: Record high water marks in A246024.

The programs for A246025, there is no canonical definition to state claims against.
-/

/-! ## A246025.P10167688028410422346

`record[A246024(n)]`
-/

namespace A246025.P10167688028410422346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246025.P10167688028410422346

/-! ## A246025.P9740782507513125569

`record[A070952(n)-n]`
-/

namespace A246025.P9740782507513125569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070952 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246025.P9740782507513125569

/-! ## A246025.P16057413462642011618

`record[1-A070951(n)+n]`
-/

namespace A246025.P16057413462642011618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A070951 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246025.P16057413462642011618

/-! ## A246025.P2564977253515296789

`record[A265703(n+1)-n]`
-/

namespace A246025.P2564977253515296789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265703 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246025.P2564977253515296789

/-! ## A246025.P2390055912059969734

`record[2-A265701(n)+n]`
-/

namespace A246025.P2390055912059969734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A265701 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246025.P2390055912059969734

/-!
# A246026: Positions of record high water marks in A246024.

The programs for A246026, there is no canonical definition to state claims against.
-/

/-! ## A246026.P8262369717684201522

`lt[A335040(n+1), A246024(n)²]`
-/

namespace A246026.P8262369717684201522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246024 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246026.P8262369717684201522

/-! ## A246026.P6926758997291764715

`lt[A051349(n), A000982(A070952(n))]`
-/

namespace A246026.P6926758997291764715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (A070952 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246026.P6926758997291764715

/-! ## A246026.P6982048129751420614

`eq[A164799(n+1), A375082(n+1)]`
-/

namespace A246026.P6982048129751420614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375082 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A246026.P6982048129751420614

/-! ## A246026.P2336536507720421862

`eq[A281945(n+1), A367580(n+1)]`
-/

namespace A246026.P2336536507720421862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367580 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A246026.P2336536507720421862

/-! ## A246026.P12425721323050754303

`eq[A291786(n+1), A365387(n+1)]`
-/

namespace A246026.P12425721323050754303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365387 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A246026.P12425721323050754303

/-!
# A246027: a(n) = n - A071049(n).

The programs for A246027, there is no canonical definition to state claims against.
-/

/-! ## A246027.P17761258489694693533

`n-A071049(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246027.P17761258489694693533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A071049 n

end

end A246027.P17761258489694693533

/-! ## A246027.P1117471425486883517

`A071048(n)-1`
-/

namespace A246027.P1117471425486883517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071048 n - 1

end

end A246027.P1117471425486883517

/-! ## A246027.P3254035733456319408

`n-∑[A151931(n)]`
-/

namespace A246027.P3254035733456319408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246027.P3254035733456319408

/-! ## A246027.P12952031884004549330

`A265322(n)-(n+1)`
-/

namespace A246027.P12952031884004549330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265322 n - (n + 1 : ℤ)

end

end A246027.P12952031884004549330

/-! ## A246027.P4627261002225713404

`A023443(A071048(n))`
-/

namespace A246027.P4627261002225713404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A071048 n).toNat

end

end A246027.P4627261002225713404

/-! ## A246027.P2903669272646874300

`-(A071049(n)+A001489(n))`
-/

namespace A246027.P2903669272646874300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A071049 n + A001489 n)

end

end A246027.P2903669272646874300

/-! ## A246027.P16693059644647856565

`n-∑{digits}[A267356(n), #]`
-/

namespace A246027.P16693059644647856565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267356 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ)

end

end A246027.P16693059644647856565

/-!
# A246028: a(n) = Product_{i in row n of A245562} Fibonacci(i+1).

The programs for A246028, the canonical program `A246028.P8741333918522624492` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246028 has offset 0).

The definition of A246028 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246028.P8741333918522624492

`A245564(and(n, 2*n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A246028

/-- `A245564(and(n, 2*n))` -/
def P8741333918522624492.Spec : Prop :=
  ∀ n, P8741333918522624492.a n = A246028 n

theorem P8741333918522624492.correct : P8741333918522624492.Spec := by
  intro n
  simp only [A246028]

end A246028

/-! ## A246028.P1631153325653177402

`A351219(A278222(n))`
-/

namespace A246028.P1631153325653177402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351219 (A278222 n).toNat

end

end A246028.P1631153325653177402

namespace A246028

/-- `A351219(A278222(n))` -/
def P1631153325653177402.Spec : Prop :=
  ∀ n, P1631153325653177402.a n = A246028 n

end A246028

/-! ## A246028.P12664218553174774638

`A091220(A246685(n))`
-/

namespace A246028.P12664218553174774638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091220 (A246685 n).toNat

end

end A246028.P12664218553174774638

namespace A246028

/-- `A091220(A246685(n))` -/
def P12664218553174774638.Spec : Prop :=
  ∀ n, P12664218553174774638.a n = A246028 n

end A246028

/-! ## A246028.P6409672505802080328

`A108414(A246596(n))`
-/

namespace A246028.P6409672505802080328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108414 (A246596 n).toNat

end

end A246028.P6409672505802080328

namespace A246028

/-- `A108414(A246596(n))` -/
def P6409672505802080328.Spec : Prop :=
  ∀ n, P6409672505802080328.a n = A246028 n

end A246028

/-! ## A246028.P11868981634324730228

`A182985(A246660(n))`
-/

namespace A246028.P11868981634324730228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182985 (A246660 n).toNat

end

end A246028.P11868981634324730228

namespace A246028

/-- `A182985(A246660(n))` -/
def P11868981634324730228.Spec : Prop :=
  ∀ n, P11868981634324730228.a n = A246028 n

end A246028

/-!
# A246029: a(n) = Product_{i in row n of A245562} prime(i).

The programs for A246029, the canonical program `A246029.P17934479731839839263` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246029 has offset 0).

The definition of A246029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246029.P17934479731839839263

`A181819(A005940(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A246029

/-- `A181819(A005940(1+n))` -/
def P17934479731839839263.Spec : Prop :=
  ∀ n, P17934479731839839263.a n = A246029 n

theorem P17934479731839839263.correct : P17934479731839839263.Spec := by
  intro n
  simp only [A246029]

end A246029

/-! ## A246029.P8413975290270502148

`∏{e}[A278222(n), A000040(#)]`
-/

namespace A246029.P8413975290270502148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A246029.P8413975290270502148

namespace A246029

/-- `∏{e}[A278222(n), A000040(#)]` -/
def P8413975290270502148.Spec : Prop :=
  ∀ n, P8413975290270502148.a n = A246029 n

end A246029

/-! ## A246029.P9627729069094266230

`∏{e}[A278222(n), A052042(#)]`
-/

namespace A246029.P9627729069094266230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A052042 (Nat.factorization (f1 n).natAbs p)

end

end A246029.P9627729069094266230

namespace A246029

/-- `∏{e}[A278222(n), A052042(#)]` -/
def P9627729069094266230.Spec : Prop :=
  ∀ n, P9627729069094266230.a n = A246029 n

end A246029

/-! ## A246029.P576321825995999924

`∏{e}[A278222(n), A095285(#)]`
-/

namespace A246029.P576321825995999924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A095285 (Nat.factorization (f1 n).natAbs p)

end

end A246029.P576321825995999924

namespace A246029

/-- `∏{e}[A278222(n), A095285(#)]` -/
def P576321825995999924.Spec : Prop :=
  ∀ n, P576321825995999924.a n = A246029 n

end A246029

/-! ## A246029.P3653121063760850622

`∏{e}[A278222(n), A008578(#+1)]`
-/

namespace A246029.P3653121063760850622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A008578 (Nat.factorization (f1 n).natAbs p + 1)

end

end A246029.P3653121063760850622

namespace A246029

/-- `∏{e}[A278222(n), A008578(#+1)]` -/
def P3653121063760850622.Spec : Prop :=
  ∀ n, P3653121063760850622.a n = A246029 n

end A246029

/-! ## A246029.P16040709401226367196

`A181819(A278222(n))`
-/

namespace A246029.P16040709401226367196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (A278222 n).toNat

end

end A246029.P16040709401226367196

namespace A246029

/-- `A181819(A278222(n))` -/
def P16040709401226367196.Spec : Prop :=
  ∀ n, P16040709401226367196.a n = A246029 n

end A246029

/-! ## A246029.P5385796449963194284

`∏{e}[A005940(n+1), A000040(#)]`
-/

namespace A246029.P5385796449963194284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A246029.P5385796449963194284

namespace A246029

/-- `∏{e}[A005940(n+1), A000040(#)]` -/
def P5385796449963194284.Spec : Prop :=
  ∀ n, P5385796449963194284.a n = A246029 n

end A246029

/-! ## A246029.P7385000002091349318

`∏{e}[A005940(n+1), A095320(#)]`
-/

namespace A246029.P7385000002091349318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A095320 (Nat.factorization (f1 n).natAbs p)

end

end A246029.P7385000002091349318

namespace A246029

/-- `∏{e}[A005940(n+1), A095320(#)]` -/
def P7385000002091349318.Spec : Prop :=
  ∀ n, P7385000002091349318.a n = A246029 n

end A246029

/-! ## A246029.P1969137106476467394

`∏{e}[A005940(n+1), A008578(#+1)]`
-/

namespace A246029.P1969137106476467394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A008578 (Nat.factorization (f1 n).natAbs p + 1)

end

end A246029.P1969137106476467394

namespace A246029

/-- `∏{e}[A005940(n+1), A008578(#+1)]` -/
def P1969137106476467394.Spec : Prop :=
  ∀ n, P1969137106476467394.a n = A246029 n

end A246029

/-! ## A246029.P4205218673199857584

`∏{e}[A005940(n+1), A100484(#)/2]`
-/

namespace A246029.P4205218673199857584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (A100484 (Nat.factorization (f1 n).natAbs p) : ℚ) / 2

end

end A246029.P4205218673199857584

namespace A246029

/-- `∏{e}[A005940(n+1), A100484(#)/2]` -/
def P4205218673199857584.Spec : Prop :=
  ∀ n, P4205218673199857584.a n = (A246029 n : ℚ)

end A246029

/-! ## A246029.P8076405336153465225

`∏{e}[A005940(n+1), A005940(A131577(#)+1)]`
-/

namespace A246029.P8076405336153465225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A005940 (A131577 (Nat.factorization (f1 n).natAbs p) + 1).toNat

end

end A246029.P8076405336153465225

namespace A246029

/-- `∏{e}[A005940(n+1), A005940(A131577(#)+1)]` -/
def P8076405336153465225.Spec : Prop :=
  ∀ n, P8076405336153465225.a n = A246029 n

end A246029

/-! ## A246029.P1959420273210341991

`∏{e}[A332815(n), A000040(#)]`
-/

namespace A246029.P1959420273210341991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A246029.P1959420273210341991

namespace A246029

/-- `∏{e}[A332815(n), A000040(#)]` -/
def P1959420273210341991.Spec : Prop :=
  ∀ n, P1959420273210341991.a n = A246029 n

end A246029

/-! ## A246029.P2846787887430679592

`runs[fp[A253081(n)]]`
-/

namespace A246029.P2846787887430679592
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253081 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A246029.P2846787887430679592

namespace A246029

/-- `runs[fp[A253081(n)]]` -/
def P2846787887430679592.Spec : Prop :=
  ∀ n, (P2846787887430679592.a n : ℤ) = A246029 n

end A246029

/-! ## A246029.P12375929705325619864

`A329900(A278159(n))`
-/

namespace A246029.P12375929705325619864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329900 (A278159 n).toNat

end

end A246029.P12375929705325619864

namespace A246029

/-- `A329900(A278159(n))` -/
def P12375929705325619864.Spec : Prop :=
  ∀ n, P12375929705325619864.a n = A246029 n

end A246029

/-!
# A246030: a(n) = (5*2^(2*n)+(-2)^(n+1))/3.

The programs for A246030, the canonical program `A246030.P2105682331889114774` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246030 has offset 0).

The definition of A246030 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*2^(2*n)+(-2)^(n+1))/3` (program `A246030.P16240047378340781769`, by `A246030.P16240047378340781769.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A246030.P18006088153636165890

`ogf((1+6x)/(1-2x-8x^2))`
-/

namespace A246030.P18006088153636165890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -2, -8] n

end

end A246030.P18006088153636165890

namespace A246030

/-- `ogf((1+6x)/(1-2x-8x^2))` -/
def P18006088153636165890.Spec : Prop :=
  ∀ n, P18006088153636165890.a n = A246030 n

/-- Found by the tactic `generating_function`. -/
theorem P18006088153636165890.correct : P18006088153636165890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246030, Nat.add_sub_cancel, A246030.P18006088153636165890.a, A246030.P2105682331889114774.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A246030

/-! ## A246030.P2105682331889114774

`2*a(n-1)+8*a(n-2)` with `a(0)=1, a(1)=8`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246030

/-- `2*a(n-1)+8*a(n-2)` -/
def P2105682331889114774.Spec : Prop :=
  ∀ n, (P2105682331889114774.a n : ℤ) = A246030 n

theorem P2105682331889114774.correct : P2105682331889114774.Spec := by
  intro n
  simp only [A246030]

end A246030

/-! ## A246030.P17864853819538359889

`A001045(n+2)²-A001045(n)²`
-/

namespace A246030.P17864853819538359889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 2) ^ 2 - A001045 n ^ 2

end

end A246030.P17864853819538359889

namespace A246030

/-- `A001045(n+2)²-A001045(n)²` -/
def P17864853819538359889.Spec : Prop :=
  ∀ n, P17864853819538359889.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17864853819538359889.correct : P17864853819538359889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P17864853819538359889.a, A246030.P2105682331889114774.a] [A001045, A001045.P7867134490160464591.a]

end A246030

/-! ## A246030.P16240047378340781769

`(5*2^(2*n)+(-2)^(n+1))/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246030.P16240047378340781769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 2 ^ (2 * n) : ℤ) + (-2) ^ (n + 1) : ℚ) / 3

end

end A246030.P16240047378340781769

namespace A246030

/-- `(5*2^(2*n)+(-2)^(n+1))/3` -/
def P16240047378340781769.Spec : Prop :=
  ∀ n, P16240047378340781769.a n = (A246030 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16240047378340781769.correct : P16240047378340781769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A246030, Nat.add_sub_cancel, A246030.P16240047378340781769.a, A246030.P2105682331889114774.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A246030, Nat.add_sub_cancel, A246030.P16240047378340781769.a, A246030.P2105682331889114774.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A246030

/-! ## A246030.P11654698450942231079

`(-2)^(n+1)+4*a(n-1)` with `a(0)=1`
-/

namespace A246030.P11654698450942231079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (-2) ^ (n + 1) + 4 * a (n - 1)

end

end A246030.P11654698450942231079

namespace A246030

/-- `(-2)^(n+1)+4*a(n-1)` -/
def P11654698450942231079.Spec : Prop :=
  ∀ n, P11654698450942231079.a n = A246030 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11654698450942231079.correct : P11654698450942231079.Spec := by
  sequence_tactic Tactics.keepers_merged [A246030] [A246030.P11654698450942231079.a, A246030.P2105682331889114774.a] []

end A246030

/-! ## A246030.P17241222407692674586

`2*(a(n-1)+4*a(n-2))` with `a(0)=1, a(1)=8`
-/

namespace A246030.P17241222407692674586
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n a =>
  2 * (a (n - 1) + 4 * a (n - 2))

end

end A246030.P17241222407692674586

namespace A246030

/-- `2*(a(n-1)+4*a(n-2))` -/
def P17241222407692674586.Spec : Prop :=
  ∀ n, (P17241222407692674586.a n : ℤ) = A246030 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17241222407692674586.correct : P17241222407692674586.Spec := by
  intro n
  simp only [A246030, Nat.add_sub_cancel, A246030.P17241222407692674586.a, A246030.P2105682331889114774.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A246030

/-! ## A246030.P4114281099420894844

`Δ[A108924(n)]`
-/

namespace A246030.P4114281099420894844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A246030.P4114281099420894844

namespace A246030

/-- `Δ[A108924(n)]` -/
def P4114281099420894844.Spec : Prop :=
  ∀ n, P4114281099420894844.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4114281099420894844.correct : P4114281099420894844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P4114281099420894844.f1, A246030.P4114281099420894844.a, A246030.P2105682331889114774.a] [A108924, A108924.P6814578711400109790.a]

end A246030

/-! ## A246030.P11546379935704760350

`abs(Δ[A083086(n)])`
-/

namespace A246030.P11546379935704760350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A246030.P11546379935704760350

namespace A246030

/-- `abs(Δ[A083086(n)])` -/
def P11546379935704760350.Spec : Prop :=
  ∀ n, P11546379935704760350.a n = A246030 n

end A246030

/-! ## A246030.P16736889285885852806

`2^n*A084214(n+1)`
-/

namespace A246030.P16736889285885852806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A084214 (n + 1)

end

end A246030.P16736889285885852806

namespace A246030

/-- `2^n*A084214(n+1)` -/
def P16736889285885852806.Spec : Prop :=
  ∀ n, P16736889285885852806.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16736889285885852806.correct : P16736889285885852806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P16736889285885852806.a, A246030.P2105682331889114774.a] [A084214, A084214.P17183988949145241867.a]

end A246030

/-! ## A246030.P2284727362305661917

`A047849(n)+∑[4^n-(-2)^n]`
-/

namespace A246030.P2284727362305661917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246030.P2284727362305661917

namespace A246030

/-- `A047849(n)+∑[4^n-(-2)^n]` -/
def P2284727362305661917.Spec : Prop :=
  ∀ n, P2284727362305661917.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2284727362305661917.correct : P2284727362305661917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P2284727362305661917.f1, A246030.P2284727362305661917.a, A246030.P2105682331889114774.a] [A047849, A047849.P12708568966129117375.a]

end A246030

/-! ## A246030.P5635429365365472787

`record[∑[(-2)^n]+2^n]-A077925(n)`
-/

namespace A246030.P5635429365365472787
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A077925 n

end

end A246030.P5635429365365472787

namespace A246030

/-- `record[∑[(-2)^n]+2^n]-A077925(n)` -/
def P5635429365365472787.Spec : Prop :=
  ∀ n, P5635429365365472787.a n = A246030 n

end A246030

/-! ## A246030.P10576382153516546977

`record[A151575(n)]+∑[4^n-(-2)^n]`
-/

namespace A246030.P10576382153516546977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151575 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A246030.P10576382153516546977

namespace A246030

/-- `record[A151575(n)]+∑[4^n-(-2)^n]` -/
def P10576382153516546977.Spec : Prop :=
  ∀ n, P10576382153516546977.a n = A246030 n

end A246030

/-! ## A246030.P10138396344791294178

`A279260(n)+A047849(n)`
-/

namespace A246030.P10138396344791294178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279260 n + A047849 n

end

end A246030.P10138396344791294178

namespace A246030

/-- `A279260(n)+A047849(n)` -/
def P10138396344791294178.Spec : Prop :=
  ∀ n, P10138396344791294178.a n = A246030 n

end A246030

/-! ## A246030.P4947692220435337283

`A370627(n)+A003674(n)`
-/

namespace A246030.P4947692220435337283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370627 n + A003674 n

end

end A246030.P4947692220435337283

namespace A246030

/-- `A370627(n)+A003674(n)` -/
def P4947692220435337283.Spec : Prop :=
  ∀ n, P4947692220435337283.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4947692220435337283.correct : P4947692220435337283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P4947692220435337283.a, A246030.P2105682331889114774.a] [A003674, A003674.P13562937148914839628.a, A370627, A370627.P11802343042202960112.a]

end A246030

/-! ## A246030.P12885126314622687755

`A136412(n)-A077925(n)`
-/

namespace A246030.P12885126314622687755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136412 n - A077925 n

end

end A246030.P12885126314622687755

namespace A246030

/-- `A136412(n)-A077925(n)` -/
def P12885126314622687755.Spec : Prop :=
  ∀ n, P12885126314622687755.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12885126314622687755.correct : P12885126314622687755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P12885126314622687755.a, A246030.P2105682331889114774.a] [A077925, A077925.P10800266129172453191.a, A136412, A136412.P16690639814129564488.a]

end A246030

/-! ## A246030.P10152838993307535803

`A040000(n)*A179607(n)`
-/

namespace A246030.P10152838993307535803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A179607 n

end

end A246030.P10152838993307535803

namespace A246030

/-- `A040000(n)*A179607(n)` -/
def P10152838993307535803.Spec : Prop :=
  ∀ n, P10152838993307535803.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10152838993307535803.correct : P10152838993307535803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P10152838993307535803.a, A246030.P2105682331889114774.a] [A040000, A040000.P13981935369101830614.a, A179607, A179607.P1902756180740851221.a]

end A246030

/-! ## A246030.P737150065228083694

`A283642(n)²-A139818(n)`
-/

namespace A246030.P737150065228083694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283642 n ^ 2 - A139818 n

end

end A246030.P737150065228083694

namespace A246030

/-- `A283642(n)²-A139818(n)` -/
def P737150065228083694.Spec : Prop :=
  ∀ n, P737150065228083694.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P737150065228083694.correct : P737150065228083694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P737150065228083694.a, A246030.P2105682331889114774.a] [A139818, A139818.P5024035291763864195.a, A283642, A283642.P8321737156268357527.a]

end A246030

/-! ## A246030.P16436553184639792481

`A054881(n+1)+A000302(n)`
-/

namespace A246030.P16436553184639792481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054881 (n + 1) + A000302 n

end

end A246030.P16436553184639792481

namespace A246030

/-- `A054881(n+1)+A000302(n)` -/
def P16436553184639792481.Spec : Prop :=
  ∀ n, P16436553184639792481.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16436553184639792481.correct : P16436553184639792481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P16436553184639792481.a, A246030.P2105682331889114774.a] [A000302, A000302.P5166485833484575275.a, A054881, A054881.P13260557678817639449.a]

end A246030

/-! ## A246030.P15803660288596244146

`A151575(n+1)+A020989(n)`
-/

namespace A246030.P15803660288596244146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151575 (n + 1) + A020989 n

end

end A246030.P15803660288596244146

namespace A246030

/-- `A151575(n+1)+A020989(n)` -/
def P15803660288596244146.Spec : Prop :=
  ∀ n, P15803660288596244146.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15803660288596244146.correct : P15803660288596244146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P15803660288596244146.a, A246030.P2105682331889114774.a] [A020989, A020989.P9732876431631059566.a, A151575, A151575.P12730425805375642226.a, A078008, A078008.P1209086084566211837.a]

end A246030

/-! ## A246030.P6874796147973584343

`A246036(n)+A192382(n+1)`
-/

namespace A246030.P6874796147973584343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246036 n + A192382 (n + 1)

end

end A246030.P6874796147973584343

namespace A246030

/-- `A246036(n)+A192382(n+1)` -/
def P6874796147973584343.Spec : Prop :=
  ∀ n, P6874796147973584343.a n = A246030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6874796147973584343.correct : P6874796147973584343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246030] [A246030.P6874796147973584343.a, A246030.P2105682331889114774.a] [A192382, A192382.P11488571878005073139.a, A246036, A246036.P8834025741473159891.a]

end A246030

/-!
# A246031: Number of ON cells in 3-D cellular automaton described in Comments, after n generations.

The programs for A246031, there is no canonical definition to state claims against.
-/

/-! ## A246031.P13026762976817196197

`(26^∑{e}[n+1, #])%A004434(A167137(n))`
-/

namespace A246031.P13026762976817196197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (26 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) (A004434 (A167137 n).toNat)

end

end A246031.P13026762976817196197

/-! ## A246031.P16219259833268853371

`A165847(n+1)%A022844(A070778(n+1))`
-/

namespace A246031.P16219259833268853371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A165847 (n + 1)) (A022844 (A070778 (n + 1)).toNat)

end

end A246031.P16219259833268853371

/-!
# A246032: a(n) = A246031(2^n-1).

The programs for A246032, there is no canonical definition to state claims against.
-/

/-! ## A246032.P3699377151409620105

`A246031(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246032.P3699377151409620105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246031 (2 ^ n - 1)

end

end A246032.P3699377151409620105

/-! ## A246032.P6674637638780255778

`record[A246031(A006068(n))]`
-/

namespace A246032.P6674637638780255778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246031 (A006068 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246032.P6674637638780255778

/-! ## A246032.P15224140884361249921

`record[A246031(A038573(n))]`
-/

namespace A246032.P15224140884361249921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246031 (A038573 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246032.P15224140884361249921

/-! ## A246032.P9241969987479559233

`record[A246031(A060142(n))]`
-/

namespace A246032.P9241969987479559233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246031 (A060142 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246032.P9241969987479559233

/-! ## A246032.P4686380274924683135

`record[A246031(A173787(n))]`
-/

namespace A246032.P4686380274924683135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246031 (A173787 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246032.P4686380274924683135

/-!
# A246033: "Convex" primes: extremal primes in the sense of Tutaj.

The programs for A246033, there is no canonical definition to state claims against.
-/

/-! ## A246033.P13704260748464794849

`A000040(A290652(n+1))`
-/

namespace A246033.P13704260748464794849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A290652 (n + 1)).toNat

end

end A246033.P13704260748464794849

/-! ## A246033.P9754373244935705897

`A008578(A290652(n+1)+1)`
-/

namespace A246033.P9754373244935705897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A290652 (n + 1) + 1).toNat

end

end A246033.P9754373244935705897

/-! ## A246033.P7526797665654850603

`A158611(A290652(n+1)+2)`
-/

namespace A246033.P7526797665654850603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A290652 (n + 1) + 2).toNat

end

end A246033.P7526797665654850603

/-! ## A246033.P9491021514489668079

`A001747(A290652(n+1)+1)/2`
-/

namespace A246033.P9491021514489668079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (A290652 (n + 1) + 1).toNat : ℚ) / 2

end

end A246033.P9491021514489668079

/-!
# A246035: Number of odd terms in f^n, where f = (1/x+1+x)*(1/y+1+y).

The programs for A246035, the canonical program `A246035.P13629347749536695249` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246035 has offset 0).

The definition of A246035 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071053, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A246035.P13629347749536695249

`A071053(n)²`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A246035

/-- `A071053(n)²` -/
def P13629347749536695249.Spec : Prop :=
  ∀ n, P13629347749536695249.a n = A246035 n

theorem P13629347749536695249.correct : P13629347749536695249.Spec := by
  intro n
  simp only [A246035]

end A246035

/-! ## A246035.P2158938012461077540

`A253102(n)^(2/3)`
-/

namespace A246035.P2158938012461077540
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A253102 n : ℝ) ^ ((2 : ℚ) / 3 : ℝ)

end

end A246035.P2158938012461077540

namespace A246035

/-- `A253102(n)^(2/3)` -/
def P2158938012461077540.Spec : Prop :=
  ∀ n, P2158938012461077540.a n = (A246035 n : ℝ)

end A246035

/-! ## A246035.P15290362175565505896

`(Δ[n²]-A071052(n))²`
-/

namespace A246035.P15290362175565505896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071052 n) ^ 2

end

end A246035.P15290362175565505896

namespace A246035

/-- `(Δ[n²]-A071052(n))²` -/
def P15290362175565505896.Spec : Prop :=
  ∀ n, P15290362175565505896.a n = A246035 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15290362175565505896.correct : P15290362175565505896.Spec := by
  sequence_tactic Tactics.offset_window_closers [A246035] [A246035.P15290362175565505896.f1, A246035.P15290362175565505896.a, A246035.P13629347749536695249.a] []

end A246035

/-! ## A246035.P13577393470163229775

`A071053(A026741(n))^2`
-/

namespace A246035.P13577393470163229775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071053 (A026741 n).toNat ^ 2

end

end A246035.P13577393470163229775

namespace A246035

/-- `A071053(A026741(n))^2` -/
def P13577393470163229775.Spec : Prop :=
  ∀ n, P13577393470163229775.a n = A246035 n

end A246035

/-! ## A246035.P162238170029714854

`A253102(n)/A071053(n)`
-/

namespace A246035.P162238170029714854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253102 n : ℚ) / (A071053 n : ℚ)

end

end A246035.P162238170029714854

namespace A246035

/-- `A253102(n)/A071053(n)` -/
def P162238170029714854.Spec : Prop :=
  ∀ n, P162238170029714854.a n = (A246035 n : ℚ)

end A246035

/-! ## A246035.P3176546908038101488

`(A246037(n)/A001316(n))²`
-/

namespace A246035.P3176546908038101488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A246037 n : ℚ) / (A001316 n : ℚ)) ^ 2

end

end A246035.P3176546908038101488

namespace A246035

/-- `(A246037(n)/A001316(n))²` -/
def P3176546908038101488.Spec : Prop :=
  ∀ n, P3176546908038101488.a n = (A246035 n : ℚ)

end A246035

/-! ## A246035.P3333605073402251966

`A246037(n)²/A102376(n)`
-/

namespace A246035.P3333605073402251966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246037 n ^ 2 : ℚ) / (A102376 n : ℚ)

end

end A246035.P3333605073402251966

namespace A246035

/-- `A246037(n)²/A102376(n)` -/
def P3333605073402251966.Spec : Prop :=
  ∀ n, P3333605073402251966.a n = (A246035 n : ℚ)

end A246035

/-! ## A246035.P13194428518389972501

`A016754((A071053(n)-1)/2)`
-/

namespace A246035.P13194428518389972501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 (SequenceMachineLib.roundAway ((A071053 n - 1 : ℚ) / 2)).toNat

end

end A246035.P13194428518389972501

namespace A246035

/-- `A016754((A071053(n)-1)/2)` -/
def P13194428518389972501.Spec : Prop :=
  ∀ n, P13194428518389972501.a n = A246035 n

end A246035

/-! ## A246035.P7175932174907551045

`A071053(n)^(A157532(n+1)-1)`
-/

namespace A246035.P7175932174907551045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071053 n : ℚ) ^ (A157532 (n + 1) - 1 : ℤ)

end

end A246035.P7175932174907551045

namespace A246035

/-- `A071053(n)^(A157532(n+1)-1)` -/
def P7175932174907551045.Spec : Prop :=
  ∀ n, P7175932174907551045.a n = (A246035 n : ℚ)

end A246035

/-! ## A246035.P4785711851282275755

`A071053(A026741(n))*A071053(n)`
-/

namespace A246035.P4785711851282275755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071053 (A026741 n).toNat * A071053 n

end

end A246035.P4785711851282275755

namespace A246035

/-- `A071053(A026741(n))*A071053(n)` -/
def P4785711851282275755.Spec : Prop :=
  ∀ n, P4785711851282275755.a n = A246035 n

end A246035

/-! ## A246035.P5832482606377555979

`A071053(n)^A020639(A004277(n))`
-/

namespace A246035.P5832482606377555979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071053 n : ℚ) ^ (A020639 (A004277 n).toNat : ℤ)

end

end A246035.P5832482606377555979

namespace A246035

/-- `A071053(n)^A020639(A004277(n))` -/
def P5832482606377555979.Spec : Prop :=
  ∀ n, P5832482606377555979.a n = (A246035 n : ℚ)

end A246035

/-! ## A246035.P2775451859302591265

`A071053(2*n)^2`
-/

namespace A246035.P2775451859302591265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071053 (2 * n) ^ 2

end

end A246035.P2775451859302591265

namespace A246035

/-- `A071053(2*n)^2` -/
def P2775451859302591265.Spec : Prop :=
  ∀ n, P2775451859302591265.a n = A246035 n

end A246035

/-! ## A246035.P4816560886054755218

`A071053(2*n)*A071053(n)`
-/

namespace A246035.P4816560886054755218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071053 (2 * n) * A071053 n

end

end A246035.P4816560886054755218

namespace A246035

/-- `A071053(2*n)*A071053(n)` -/
def P4816560886054755218.Spec : Prop :=
  ∀ n, P4816560886054755218.a n = A246035 n

end A246035

/-! ## A246035.P7725605645109238788

`A000290(A071053(2*n))`
-/

namespace A246035.P7725605645109238788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A071053 (2 * n)).toNat

end

end A246035.P7725605645109238788

namespace A246035

/-- `A000290(A071053(2*n))` -/
def P7725605645109238788.Spec : Prop :=
  ∀ n, P7725605645109238788.a n = A246035 n

end A246035

/-! ## A246035.P12319217976954882831

`A005563(A071053(n)-1)+1`
-/

namespace A246035.P12319217976954882831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 (A071053 n - 1).toNat + 1

end

end A246035.P12319217976954882831

namespace A246035

/-- `A005563(A071053(n)-1)+1` -/
def P12319217976954882831.Spec : Prop :=
  ∀ n, P12319217976954882831.a n = A246035 n

end A246035

/-! ## A246035.P7428767978976061505

`A267148(lcm(2, n))²`
-/

namespace A246035.P7428767978976061505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 (Nat.lcm 2 n) ^ 2

end

end A246035.P7428767978976061505

namespace A246035

/-- `A267148(lcm(2, n))²` -/
def P7428767978976061505.Spec : Prop :=
  ∀ n, P7428767978976061505.a n = A246035 n

end A246035

/-! ## A246035.P10341939700832418178

`A267148(A109043(n))²`
-/

namespace A246035.P10341939700832418178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 (A109043 n).toNat ^ 2

end

end A246035.P10341939700832418178

namespace A246035

/-- `A267148(A109043(n))²` -/
def P10341939700832418178.Spec : Prop :=
  ∀ n, P10341939700832418178.a n = A246035 n

end A246035

/-! ## A246035.P1288217607433818508

`A118911(2*n)²`
-/

namespace A246035.P1288217607433818508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118911 (2 * n) ^ 2

end

end A246035.P1288217607433818508

namespace A246035

/-- `A118911(2*n)²` -/
def P1288217607433818508.Spec : Prop :=
  ∀ n, P1288217607433818508.a n = A246035 n

/-- Found by the tactic `unfold_references`. -/
theorem P1288217607433818508.correct : P1288217607433818508.Spec := by
  intro n
  simp only [A246035, Nat.add_sub_cancel, A246035.P1288217607433818508.a, A246035.P13629347749536695249.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A071052, A071052.P6277287938658001086.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A246035

/-! ## A246035.P11988856803339761024

`A267148(2*n)²`
-/

namespace A246035.P11988856803339761024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 (2 * n) ^ 2

end

end A246035.P11988856803339761024

namespace A246035

/-- `A267148(2*n)²` -/
def P11988856803339761024.Spec : Prop :=
  ∀ n, P11988856803339761024.a n = A246035 n

end A246035

/-! ## A246035.P11865480561612771223

`A253102(n)/A118911(2*n)`
-/

namespace A246035.P11865480561612771223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253102 n : ℚ) / (A118911 (2 * n) : ℚ)

end

end A246035.P11865480561612771223

namespace A246035

/-- `A253102(n)/A118911(2*n)` -/
def P11865480561612771223.Spec : Prop :=
  ∀ n, P11865480561612771223.a n = (A246035 n : ℚ)

end A246035

/-!
# A246036: Expansion of (1+4*x)/((1+2*x)*(1-4*x)).

The programs for A246036, the canonical program `A246036.P8834025741473159891` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246036 has offset 0).

The definition of A246036 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x)/(1-2x-8x^2))` (program `A246036.P8834025741473159891`, by `A246036.P8834025741473159891.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A246036.P8834025741473159891

`ogf((1+4x)/(1-2x-8x^2))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246036

/-- `ogf((1+4x)/(1-2x-8x^2))` -/
def P8834025741473159891.Spec : Prop :=
  ∀ n, P8834025741473159891.a n = A246036 n

theorem P8834025741473159891.correct : P8834025741473159891.Spec := by
  intro n
  simp only [A246036]

end A246036

/-! ## A246036.P3948516567296727529

`(4^(1+n)-(-2)^n)/3`
-/

namespace A246036.P3948516567296727529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ (1 + n) : ℤ) - (-2) ^ n : ℚ) / 3

end

end A246036.P3948516567296727529

namespace A246036

/-- `(4^(1+n)-(-2)^n)/3` -/
def P3948516567296727529.Spec : Prop :=
  ∀ n, P3948516567296727529.a n = (A246036 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3948516567296727529.correct : P3948516567296727529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P3948516567296727529.a, A246036.P8834025741473159891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A246036

/-! ## A246036.P15420875330407910957

`2*a(n-1)+8*a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A246036.P15420875330407910957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  2 * a (n - 1) + 8 * a (n - 2)

end

end A246036.P15420875330407910957

namespace A246036

/-- `2*a(n-1)+8*a(n-2)` -/
def P15420875330407910957.Spec : Prop :=
  ∀ n, (P15420875330407910957.a n : ℤ) = A246036 n

/-- Found by the tactic `generating_function`. -/
theorem P15420875330407910957.correct : P15420875330407910957.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P15420875330407910957.a, A246036.P8834025741473159891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A246036

/-! ## A246036.P12514342042897758714

`2^n*A001045(n+2)`
-/

namespace A246036.P12514342042897758714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001045 (n + 2)

end

end A246036.P12514342042897758714

namespace A246036

/-- `2^n*A001045(n+2)` -/
def P12514342042897758714.Spec : Prop :=
  ∀ n, P12514342042897758714.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12514342042897758714.correct : P12514342042897758714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P12514342042897758714.a, A246036.P8834025741473159891.a] [A001045, A001045.P7867134490160464591.a]

end A246036

/-! ## A246036.P7537390697812296929

`2*(4^n-a(n-1))` with `a(0)=1`
-/

namespace A246036.P7537390697812296929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((4 ^ n : ℤ) - a (n - 1))

end

end A246036.P7537390697812296929

namespace A246036

/-- `2*(4^n-a(n-1))` -/
def P7537390697812296929.Spec : Prop :=
  ∀ n, P7537390697812296929.a n = A246036 n

/-- Found by the tactic `generating_function`. -/
theorem P7537390697812296929.correct : P7537390697812296929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P7537390697812296929.a, A246036.P8834025741473159891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A246036

/-! ## A246036.P17002777766676557407

`2*(a(n-1)+4*a(n-2))` with `a(0)=1, a(1)=6`
-/

namespace A246036.P17002777766676557407
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  2 * (a (n - 1) + 4 * a (n - 2))

end

end A246036.P17002777766676557407

namespace A246036

/-- `2*(a(n-1)+4*a(n-2))` -/
def P17002777766676557407.Spec : Prop :=
  ∀ n, (P17002777766676557407.a n : ℤ) = A246036 n

/-- Found by the tactic `generating_function`. -/
theorem P17002777766676557407.correct : P17002777766676557407.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P17002777766676557407.a, A246036.P8834025741473159891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A246036

/-! ## A246036.P8335553981859963657

`4^(n+1)/2-a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A246036.P8335553981859963657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (4 ^ (n + 1) : ℚ) / 2 - a (n - 1) - a (n - 1)

end

end A246036.P8335553981859963657

namespace A246036

/-- `4^(n+1)/2-a(n-1)-a(n-1)` -/
def P8335553981859963657.Spec : Prop :=
  ∀ n, P8335553981859963657.a n = (A246036 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8335553981859963657.correct : P8335553981859963657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P8335553981859963657.a, A246036.P8834025741473159891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A246036

/-! ## A246036.P6139259243023215917

`2^n*A283642(n)`
-/

namespace A246036.P6139259243023215917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A283642 n

end

end A246036.P6139259243023215917

namespace A246036

/-- `2^n*A283642(n)` -/
def P6139259243023215917.Spec : Prop :=
  ∀ n, P6139259243023215917.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6139259243023215917.correct : P6139259243023215917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P6139259243023215917.a, A246036.P8834025741473159891.a] [A283642, A283642.P8321737156268357527.a]

end A246036

/-! ## A246036.P8176908507743513837

`Δ[A084175(n+1)/2]`
-/

namespace A246036.P8176908507743513837
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084175 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A246036.P8176908507743513837

namespace A246036

/-- `Δ[A084175(n+1)/2]` -/
def P8176908507743513837.Spec : Prop :=
  ∀ n, P8176908507743513837.a n = (A246036 n : ℚ)

end A246036

/-! ## A246036.P9903297650817338257

`Δ[A015249(n+2)/2]`
-/

namespace A246036.P9903297650817338257
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015249 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A246036.P9903297650817338257

namespace A246036

/-- `Δ[A015249(n+2)/2]` -/
def P9903297650817338257.Spec : Prop :=
  ∀ n, P9903297650817338257.a n = (A246036 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9903297650817338257.correct : P9903297650817338257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P9903297650817338257.f1, A246036.P9903297650817338257.a, A246036.P8834025741473159891.a, A015249, A015249.P17924201556753377497.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4] [1, -2, -8] [1, -3, -6, 8] [1, -5, -8, 44, 32, -64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A246036

/-! ## A246036.P14950167660345473412

`Δ[A084152(n+2)/2]`
-/

namespace A246036.P14950167660345473412
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084152 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A246036.P14950167660345473412

namespace A246036

/-- `Δ[A084152(n+2)/2]` -/
def P14950167660345473412.Spec : Prop :=
  ∀ n, P14950167660345473412.a n = (A246036 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14950167660345473412.correct : P14950167660345473412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246036, Nat.add_sub_cancel, A246036.P14950167660345473412.f1, A246036.P14950167660345473412.a, A246036.P8834025741473159891.a, A084152, A084152.P7589599783554655838.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4] [1, -2, -8] [1, -3, -6, 8] [1, -5, -8, 44, 32, -64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A246036

/-! ## A246036.P8631498772850155432

`2^n*A152046(n+2)`
-/

namespace A246036.P8631498772850155432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A152046 (n + 2)

end

end A246036.P8631498772850155432

namespace A246036

/-- `2^n*A152046(n+2)` -/
def P8631498772850155432.Spec : Prop :=
  ∀ n, P8631498772850155432.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8631498772850155432.correct : P8631498772850155432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P8631498772850155432.a, A246036.P8834025741473159891.a] [A152046, A152046.P13952024652910597718.a]

end A246036

/-! ## A246036.P18334890546621984134

`2^n*A167167(n+2)`
-/

namespace A246036.P18334890546621984134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A167167 (n + 2)

end

end A246036.P18334890546621984134

namespace A246036

/-- `2^n*A167167(n+2)` -/
def P18334890546621984134.Spec : Prop :=
  ∀ n, P18334890546621984134.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18334890546621984134.correct : P18334890546621984134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P18334890546621984134.a, A246036.P8834025741473159891.a] [A167167, A167167.P17974941635176137961.a]

end A246036

/-! ## A246036.P3777201488640472905

`(∑[A014113(n)]+1)*2^n`
-/

namespace A246036.P3777201488640472905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014113 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * (2 ^ n : ℤ)

end

end A246036.P3777201488640472905

namespace A246036

/-- `(∑[A014113(n)]+1)*2^n` -/
def P3777201488640472905.Spec : Prop :=
  ∀ n, P3777201488640472905.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3777201488640472905.correct : P3777201488640472905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P3777201488640472905.f1, A246036.P3777201488640472905.a, A246036.P8834025741473159891.a] [A014113, A014113.P15218329138423502317.a]

end A246036

/-! ## A246036.P11359928547068858257

`2^(n-1)*A014113(n+2)`
-/

namespace A246036.P11359928547068858257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A014113 (n + 2) : ℚ)

end

end A246036.P11359928547068858257

namespace A246036

/-- `2^(n-1)*A014113(n+2)` -/
def P11359928547068858257.Spec : Prop :=
  ∀ n, P11359928547068858257.a n = (A246036 n : ℚ)

end A246036

/-! ## A246036.P2500935379976502842

`(2*A000975(n)+1)*2^n`
-/

namespace A246036.P2500935379976502842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A000975 n + 1) * (2 ^ n : ℤ)

end

end A246036.P2500935379976502842

namespace A246036

/-- `(2*A000975(n)+1)*2^n` -/
def P2500935379976502842.Spec : Prop :=
  ∀ n, P2500935379976502842.a n = A246036 n

end A246036

/-! ## A246036.P7729315821365341497

`2^(n-1)*A078008(n+3)`
-/

namespace A246036.P7729315821365341497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A078008 (n + 3) : ℚ)

end

end A246036.P7729315821365341497

namespace A246036

/-- `2^(n-1)*A078008(n+3)` -/
def P7729315821365341497.Spec : Prop :=
  ∀ n, P7729315821365341497.a n = (A246036 n : ℚ)

end A246036

/-! ## A246036.P538785282167665184

`2^(n-2)*A097073(n+3)`
-/

namespace A246036.P538785282167665184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A097073 (n + 3) : ℚ)

end

end A246036.P538785282167665184

namespace A246036

/-- `2^(n-2)*A097073(n+3)` -/
def P538785282167665184.Spec : Prop :=
  ∀ n, P538785282167665184.a n = (A246036 n : ℚ)

end A246036

/-! ## A246036.P14982138273477563120

`4*a(n-1)-A122803(n)` with `a(0)=1`
-/

namespace A246036.P14982138273477563120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) - A122803 n

end

end A246036.P14982138273477563120

namespace A246036

/-- `4*a(n-1)-A122803(n)` -/
def P14982138273477563120.Spec : Prop :=
  ∀ n, P14982138273477563120.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14982138273477563120.correct : P14982138273477563120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P14982138273477563120.a, A246036.P8834025741473159891.a] [A122803, A122803.P220057073400853330.a]

end A246036

/-! ## A246036.P4842164258172033169

`A081654(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A246036.P4842164258172033169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081654 n - (a (n - 1) + a (n - 1))

end

end A246036.P4842164258172033169

namespace A246036

/-- `A081654(n)-(a(n-1)+a(n-1))` -/
def P4842164258172033169.Spec : Prop :=
  ∀ n, P4842164258172033169.a n = A246036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4842164258172033169.correct : P4842164258172033169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246036] [A246036.P4842164258172033169.a, A246036.P8834025741473159891.a] [A081654, A081654.P4228247074488378027.a]

end A246036

/-!
# A246037: Number of odd terms in f^n, where f = (1/x+1+x)*(1/y+y).

The programs for A246037, the canonical program `A246037.P6060642650398238113` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246037 has offset 0).

The definition of A246037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246037.P6060642650398238113

`A001316(n)*A071053(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A246037

/-- `A001316(n)*A071053(n)` -/
def P6060642650398238113.Spec : Prop :=
  ∀ n, P6060642650398238113.a n = A246037 n

theorem P6060642650398238113.correct : P6060642650398238113.Spec := by
  intro n
  simp only [A246037]

end A246037

/-! ## A246037.P4038782373176357545

`2^A000120(n)*A071053(n)`
-/

namespace A246037.P4038782373176357545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000120 n : ℤ) * (A071053 n : ℚ)

end

end A246037.P4038782373176357545

namespace A246037

/-- `2^A000120(n)*A071053(n)` -/
def P4038782373176357545.Spec : Prop :=
  ∀ n, P4038782373176357545.a n = (A246037 n : ℚ)

end A246037

/-! ## A246037.P15630400873728801746

`lcm(A253102(n)^(1/3), A001316(n))`
-/

namespace A246037.P15630400873728801746
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((A253102 n : ℝ) ^ ((1 : ℚ) / 3 : ℝ))) (A001316 n)

end

end A246037.P15630400873728801746

namespace A246037

/-- `lcm(A253102(n)^(1/3), A001316(n))` -/
def P15630400873728801746.Spec : Prop :=
  ∀ n, (P15630400873728801746.a n : ℤ) = A246037 n

end A246037

/-! ## A246037.P8240061937990353226

`A000079(A000120(n))*A071053(n)`
-/

namespace A246037.P8240061937990353226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A000120 n).toNat * A071053 n

end

end A246037.P8240061937990353226

namespace A246037

/-- `A000079(A000120(n))*A071053(n)` -/
def P8240061937990353226.Spec : Prop :=
  ∀ n, P8240061937990353226.a n = A246037 n

end A246037

/-! ## A246037.P14446230693164616580

`A011782(A000120(n)+1)*A071053(n)`
-/

namespace A246037.P14446230693164616580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A000120 n + 1).toNat * A071053 n

end

end A246037.P14446230693164616580

namespace A246037

/-- `A011782(A000120(n)+1)*A071053(n)` -/
def P14446230693164616580.Spec : Prop :=
  ∀ n, P14446230693164616580.a n = A246037 n

end A246037

/-! ## A246037.P886724449653351737

`(A006046(n+1)-A006046(n))*A071053(n)`
-/

namespace A246037.P886724449653351737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006046 (n + 1) - A006046 n) * A071053 n

end

end A246037.P886724449653351737

namespace A246037

/-- `(A006046(n+1)-A006046(n))*A071053(n)` -/
def P886724449653351737.Spec : Prop :=
  ∀ n, P886724449653351737.a n = A246037 n

end A246037

/-! ## A246037.P16492208511112218378

`A001316(n)*A267148(2*n)`
-/

namespace A246037.P16492208511112218378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n * A267148 (2 * n)

end

end A246037.P16492208511112218378

namespace A246037

/-- `A001316(n)*A267148(2*n)` -/
def P16492208511112218378.Spec : Prop :=
  ∀ n, P16492208511112218378.a n = A246037 n

end A246037

/-! ## A246037.P11824212562721689493

`lcm(A001316(n), A118911(2*n))`
-/

namespace A246037.P11824212562721689493
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001316 n) (A118911 (2 * n))

end

end A246037.P11824212562721689493

namespace A246037

/-- `lcm(A001316(n), A118911(2*n))` -/
def P11824212562721689493.Spec : Prop :=
  ∀ n, (P11824212562721689493.a n : ℤ) = A246037 n

end A246037

/-! ## A246037.P6046442971172815323

`Δ[A006046(n)]*A267148(2*n)`
-/

namespace A246037.P6046442971172815323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A267148 (2 * n)

end

end A246037.P6046442971172815323

namespace A246037

/-- `Δ[A006046(n)]*A267148(2*n)` -/
def P6046442971172815323.Spec : Prop :=
  ∀ n, P6046442971172815323.a n = A246037 n

end A246037

/-! ## A246037.P17516163798173125982

`(A006046(2*n+1)-A006046(2*n))*A267148(2*n)`
-/

namespace A246037.P17516163798173125982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006046 (2 * n + 1) - A006046 (2 * n)) * A267148 (2 * n)

end

end A246037.P17516163798173125982

namespace A246037

/-- `(A006046(2*n+1)-A006046(2*n))*A267148(2*n)` -/
def P17516163798173125982.Spec : Prop :=
  ∀ n, P17516163798173125982.a n = A246037 n

end A246037

/-! ## A246037.P9227680627879045832

`(A237120(2*n)+1)*A001316(n)`
-/

namespace A246037.P9227680627879045832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A237120 (2 * n) + 1) * A001316 n

end

end A246037.P9227680627879045832

namespace A246037

/-- `(A237120(2*n)+1)*A001316(n)` -/
def P9227680627879045832.Spec : Prop :=
  ∀ n, P9227680627879045832.a n = A246037 n

/-- Found by the tactic `unfold_references`. -/
theorem P9227680627879045832.correct : P9227680627879045832.Spec := by
  intro n
  simp only [A246037, Nat.add_sub_cancel, A246037.P9227680627879045832.a, A246037.P6060642650398238113.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A237120, A237120.P7569863392014985922.a, A071052, A071052.P6277287938658001086.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A246037

/-! ## A246037.P2532523390357494249

`A000005(A019565(n))*A071053(n)`
-/

namespace A246037.P2532523390357494249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A019565 n).toNat * A071053 n

end

end A246037.P2532523390357494249

namespace A246037

/-- `A000005(A019565(n))*A071053(n)` -/
def P2532523390357494249.Spec : Prop :=
  ∀ n, P2532523390357494249.a n = A246037 n

end A246037

/-!
# A246038: G.f.: (1+2x)(1+2x+4x^2)/(1-3x-8x^3-8x^4).

The programs for A246038, there is no canonical definition to state claims against.
-/

/-! ## A246038.P7743026194237843973

`A246039(2^n-1)`
-/

namespace A246038.P7743026194237843973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246039 (2 ^ n - 1)

end

end A246038.P7743026194237843973

/-! ## A246038.P3586906996605991969

`record[A246039(A227351(n))]`
-/

namespace A246038.P3586906996605991969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246039 (A227351 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246038.P3586906996605991969

/-! ## A246038.P157483156678538013

`record[A246039(A341916(n))]`
-/

namespace A246038.P157483156678538013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246039 (A341916 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246038.P157483156678538013

/-! ## A246038.P246034700010470810

`record[A246039(A037013(n+1))]`
-/

namespace A246038.P246034700010470810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246039 (A037013 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246038.P246034700010470810

/-!
# A246039: Number of odd terms in f^n, where f = (1/x+1+x)*(1/y+y)+1.

The programs for A246039, there is no canonical definition to state claims against.
-/

/-! ## A246039.P583227930482814364

`or(A247666(n), A333638(A333668(n+2)))`
-/

namespace A246039.P583227930482814364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A247666 n) (A333638 (A333668 (n + 2)).toNat)

end

end A246039.P583227930482814364

/-! ## A246039.P11163855471424048606

`or(A062977(A401223(n+1)), A275667(2*n))`
-/

namespace A246039.P11163855471424048606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A062977 (A401223 (n + 1)).toNat) (A275667 (2 * n))

end

end A246039.P11163855471424048606

/-!
# A246040: a(1)=1; a(n)=Sum_{k=1..n-1} Stirling_1(n,k)*a(k).

The programs for A246040, there is no canonical definition to state claims against.
-/

/-! ## A246040.P17014221595912796510

`(-1)^n*A086555(n+1)`
-/

namespace A246040.P17014221595912796510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A086555 (n + 1)

end

end A246040.P17014221595912796510

/-! ## A246040.P13590273450320442920

`A086555(1+n)/(-1)^n`
-/

namespace A246040.P13590273450320442920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086555 (1 + n) : ℚ) / ((-1) ^ n : ℚ)

end

end A246040.P13590273450320442920

/-! ## A246040.P2944791315340009594

`A086555(n+1)*A165326(n+1)`
-/

namespace A246040.P2944791315340009594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086555 (n + 1) * A165326 (n + 1)

end

end A246040.P2944791315340009594

/-! ## A246040.P16593305103200465326

`A086555(n+1)*A102560(A014601(n))`
-/

namespace A246040.P16593305103200465326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086555 (n + 1) * A102560 (A014601 n).toNat

end

end A246040.P16593305103200465326

/-! ## A246040.P15580442828264456828

`A086555(n+1)*A130595(A000217(n))`
-/

namespace A246040.P15580442828264456828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086555 (n + 1) * A130595 (A000217 n).toNat

end

end A246040.P15580442828264456828

/-!
# A246043: Biprimatic permutable numbers: Decimal numbers whose digits can be arranged to form exactly two prime numbers. No leading zeros.

The programs for A246043, there is no canonical definition to state claims against.
-/

/-! ## A246043.P11217088180018799110

`eq[2, A046810(n+1)]+1`
-/

namespace A246043.P11217088180018799110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A246043.P11217088180018799110

/-! ## A246043.P9171710825688104337

`eq[n, xor(n, a(A046810(n)))]` with `a(0)=3`
-/

namespace A246043.P9171710825688104337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f2 =>
  Nat.xor n (f2 (A046810 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A246043.P9171710825688104337

/-! ## A246043.P16755269296846742599

`eq[2, A046810(A028310(n))]`
-/

namespace A246043.P16755269296846742599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A246043.P16755269296846742599

/-! ## A246043.P16407788011811754679

`A063660(eq[2, A046810(n+1)])`
-/

namespace A246043.P16407788011811754679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063660 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A246043.P16407788011811754679

/-! ## A246043.P5171958255482205184

`eq[2, A046810(A060000(n+1))]`
-/

namespace A246043.P5171958255482205184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A246043.P5171958255482205184

/-! ## A246043.P11378622207635623203

`eq[2, A046810(A065033(2*n))]`
-/

namespace A246043.P11378622207635623203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A246043.P11378622207635623203

/-! ## A246043.P6335797319931353182

`eq[2, A046810(A233583(n+1))]`
-/

namespace A246043.P6335797319931353182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A246043.P6335797319931353182

/-!
# A246044: Monoprimatic permutable primes: Decimal prime numbers whose digits cannot be rearranged to form another prime number. No leading zeros allowed.

The programs for A246044, there is no canonical definition to state claims against.
-/

/-! ## A246044.P10159405115935364274

`p?[A245808(n+1)]`
-/

namespace A246044.P10159405115935364274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A246044.P10159405115935364274

/-! ## A246044.P5218949799698810598

`∩[A348283(n+1), A245808(n+1)]`
-/

namespace A246044.P5218949799698810598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348283 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P5218949799698810598

/-! ## A246044.P5342331790422357196

`∩[A143260(n+1), A245808(n+1)]`
-/

namespace A246044.P5342331790422357196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143260 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P5342331790422357196

/-! ## A246044.P1356841792415550458

`∩[A000040(n+1), A245808(n+1)]`
-/

namespace A246044.P1356841792415550458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P1356841792415550458

/-! ## A246044.P18133051816226917391

`∩[A008578(n+1), A245808(n+1)]`
-/

namespace A246044.P18133051816226917391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P18133051816226917391

/-! ## A246044.P1173249216229237799

`∩[A046022(n+1), A245808(n+1)]`
-/

namespace A246044.P1173249216229237799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P1173249216229237799

/-! ## A246044.P11157884320655211887

`∩[A051948(n+1), A245808(n+1)]`
-/

namespace A246044.P11157884320655211887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P11157884320655211887

/-! ## A246044.P6473456831515727779

`∩[A062972(n+1), A245808(n+1)]`
-/

namespace A246044.P6473456831515727779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P6473456831515727779

/-! ## A246044.P160367830528542030

`∩[A066050(n+1), A245808(n+1)]`
-/

namespace A246044.P160367830528542030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P160367830528542030

/-! ## A246044.P4265619800695176842

`∩[A067126(n+1), A245808(n+1)]`
-/

namespace A246044.P4265619800695176842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P4265619800695176842

/-! ## A246044.P7784335306006642123

`∩[A076805(n+1), A245808(n+1)]`
-/

namespace A246044.P7784335306006642123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P7784335306006642123

/-! ## A246044.P17853905700034602657

`∩[A116974(n+1), A245808(n+1)]`
-/

namespace A246044.P17853905700034602657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P17853905700034602657

/-! ## A246044.P6023636968442501729

`∩[A158611(n+1), A245808(n+1)]`
-/

namespace A246044.P6023636968442501729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P6023636968442501729

/-! ## A246044.P9180046874726665072

`∩[A175787(n+1), A245808(n+1)]`
-/

namespace A246044.P9180046874726665072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P9180046874726665072

/-! ## A246044.P13055516617900014054

`∩[A251595(n+1), A245808(n+1)]`
-/

namespace A246044.P13055516617900014054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251595 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P13055516617900014054

/-! ## A246044.P150299966964515520

`filter[A245808(n+1), A010051(#)]`
-/

namespace A246044.P150299966964515520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A246044.P150299966964515520

/-! ## A246044.P10824584593543743463

`∩[A106843(n+1), A245808(n+1)]`
-/

namespace A246044.P10824584593543743463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P10824584593543743463

/-! ## A246044.P479967569723238644

`filter[A245808(n+1), A080339(#)]`
-/

namespace A246044.P479967569723238644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A246044.P479967569723238644

/-! ## A246044.P851601765828460999

`record[A051698(n)/A046810(A051698(n))]`
-/

namespace A246044.P851601765828460999
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051698 n : ℚ) / (A046810 (A051698 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246044.P851601765828460999

/-! ## A246044.P14796939508454057242

`∩[A005180(n+1), A245808(n+1)]`
-/

namespace A246044.P14796939508454057242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246044.P14796939508454057242

/-!
# A246045: Biprimatic permutable primes: prime numbers whose digits can be rearranged to form exactly one other prime number. No leading zeros allowed.

The programs for A246045, there is no canonical definition to state claims against.
-/

/-! ## A246045.P10105772419881145380

`p?[A246043(n+1)]`
-/

namespace A246045.P10105772419881145380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A246045.P10105772419881145380

/-! ## A246045.P4736810504880903768

`∩[A000040(n+1), A246043(n+1)]`
-/

namespace A246045.P4736810504880903768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P4736810504880903768

/-! ## A246045.P5554982582916556506

`∩[A004139(n+1), A246043(n+1)]`
-/

namespace A246045.P5554982582916556506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P5554982582916556506

/-! ## A246045.P3404649026232505354

`∩[A006005(n+1), A246043(n+1)]`
-/

namespace A246045.P3404649026232505354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P3404649026232505354

/-! ## A246045.P13111950510766137644

`∩[A008578(n+1), A246043(n+1)]`
-/

namespace A246045.P13111950510766137644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P13111950510766137644

/-! ## A246045.P5993924418810402581

`∩[A033946(n+1), A246043(n+1)]`
-/

namespace A246045.P5993924418810402581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P5993924418810402581

/-! ## A246045.P14095439144414512650

`∩[A045319(n+1), A246043(n+1)]`
-/

namespace A246045.P14095439144414512650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P14095439144414512650

/-! ## A246045.P7543912941735255843

`∩[A045344(n+1), A246043(n+1)]`
-/

namespace A246045.P7543912941735255843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P7543912941735255843

/-! ## A246045.P16909792011986549073

`∩[A046022(n+1), A246043(n+1)]`
-/

namespace A246045.P16909792011986549073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P16909792011986549073

/-! ## A246045.P2661162887062225014

`∩[A051948(n+1), A246043(n+1)]`
-/

namespace A246045.P2661162887062225014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P2661162887062225014

/-! ## A246045.P4277284681777815159

`∩[A053813(n+1), A246043(n+1)]`
-/

namespace A246045.P4277284681777815159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P4277284681777815159

/-! ## A246045.P15419766177053945592

`∩[A055387(n+1), A246043(n+1)]`
-/

namespace A246045.P15419766177053945592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P15419766177053945592

/-! ## A246045.P17260416987399917756

`∩[A060634(n+1), A246043(n+1)]`
-/

namespace A246045.P17260416987399917756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060634 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P17260416987399917756

/-! ## A246045.P3113863626587135758

`∩[A062972(n+1), A246043(n+1)]`
-/

namespace A246045.P3113863626587135758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P3113863626587135758

/-! ## A246045.P16696816670696923700

`∩[A065091(n+1), A246043(n+1)]`
-/

namespace A246045.P16696816670696923700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P16696816670696923700

/-! ## A246045.P4006719234965123266

`∩[A065396(n+1), A246043(n+1)]`
-/

namespace A246045.P4006719234965123266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P4006719234965123266

/-! ## A246045.P12725532513588330200

`∩[A067126(n+1), A246043(n+1)]`
-/

namespace A246045.P12725532513588330200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P12725532513588330200

/-! ## A246045.P16259126650075368008

`∩[A075763(n+1), A246043(n+1)]`
-/

namespace A246045.P16259126650075368008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P16259126650075368008

/-! ## A246045.P14413293418664343300

`∩[A083249(n+1), A246043(n+1)]`
-/

namespace A246045.P14413293418664343300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P14413293418664343300

/-! ## A246045.P10686387972010162508

`∩[A140826(n+1), A246043(n+1)]`
-/

namespace A246045.P10686387972010162508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246045.P10686387972010162508

/-!
# A246046: [Pi((n + Pi/2)/(Pi -1) - 1/2)]; complement of A062389.

The programs for A246046, there is no canonical definition to state claims against.
-/

/-! ## A246046.P2611683914438197903

`lt[round(tan(n)), tanh(n)]`
-/

namespace A246046.P2611683914438197903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tan (n : ℝ))

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tanh (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A246046.P2611683914438197903

/-! ## A246046.P9372950774670982911

`lt[acot(n), ratio[cos(n)]]`
-/

namespace A246046.P9372950774670982911
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (n : ℝ)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) / f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246046.P9372950774670982911

/-! ## A246046.P15065468461422890937

`lt[acot(n), Δ[tan(n)]]`
-/

namespace A246046.P15065468461422890937
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (n : ℝ)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246046.P15065468461422890937

/-! ## A246046.P99920896317010176

`comp[round(π*n)]+1`
-/

namespace A246046.P99920896317010176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (n : ℝ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A246046.P99920896317010176

/-! ## A246046.P12109475886003980509

`lt[tan(n)+1, atan(n)]`
-/

namespace A246046.P12109475886003980509
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (n : ℝ) + 1

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246046.P12109475886003980509

/-! ## A246046.P6350957836641890987

`lt[1, atan(n)-tan(n)]`
-/

namespace A246046.P6350957836641890987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ) - Real.tan (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A246046.P6350957836641890987

/-! ## A246046.P5947757855305515834

`lt[(n^tan(n))², n]`
-/

namespace A246046.P5947757855305515834
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n : ℝ) ^ (Real.tan (n : ℝ))) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A246046.P5947757855305515834

/-! ## A246046.P3059646294700775771

`lt[∑[n]^tan(n), n]`
-/

namespace A246046.P3059646294700775771
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ) ^ (Real.tan (n : ℝ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℝ)) n

end

end A246046.P3059646294700775771

/-! ## A246046.P8275576651314102775

`lt[2*n*tan(n), n]`
-/

namespace A246046.P8275576651314102775
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℝ) * Real.tan (n : ℝ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A246046.P8275576651314102775

/-! ## A246046.P14076722200257487273

`lt[ratio[n+1], Δ[tan(n)]]`
-/

namespace A246046.P14076722200257487273
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def f4 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (n : ℝ)

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f3 j) n

end

end A246046.P14076722200257487273

/-!
# A246047: Irregular triangle read by rows, of partial serial probabilities T(n,k)_{2,3} (see "comments" for definitions and explanation).

The programs for A246047, there is no canonical definition to state claims against.
-/

/-! ## A246047.P12361043699092604567

`abs(A290885(Δ[A003261(n+1)]))`
-/

namespace A246047.P12361043699092604567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A290885 (f1 (n + 1) - f1 n).toNat|

end

end A246047.P12361043699092604567

/-! ## A246047.P11647117602979879674

`A059905(gcd(A000165(n), A130129(n)))`
-/

namespace A246047.P11647117602979879674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059905 (Int.gcd (A000165 n) (A130129 n))

end

end A246047.P11647117602979879674

/-! ## A246047.P904533228618527264

`A016116(A032555(n+1))*A238350(n)`
-/

namespace A246047.P904533228618527264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A032555 (n + 1)).toNat * A238350 n

end

end A246047.P904533228618527264

/-! ## A246047.P12108799297064441989

`and(A056391(n+1), A059252(A041150(n)))`
-/

namespace A246047.P12108799297064441989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A056391 (n + 1)) (A059252 (A041150 n).toNat)

end

end A246047.P12108799297064441989

/-! ## A246047.P14060998122025765775

`and(A048671(A072486(n+1)), A056391(n+1))`
-/

namespace A246047.P14060998122025765775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048671 (A072486 (n + 1)).toNat) (A056391 (n + 1))

end

end A246047.P14060998122025765775

/-!
# A246050: Number of endofunctions on [2n] where the smallest cycle length equals n.

The programs for A246050, there is no canonical definition to state claims against.
-/

/-! ## A246050.P1064178022585875856

`A243098(C(2*n+1, 2)+n)`
-/

namespace A246050.P1064178022585875856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243098 (Nat.choose (2 * n + 1) 2 + n)

end

end A246050.P1064178022585875856

/-! ## A246050.P18304780382791160055

`A246049(C(2*n+1, 2)+n)`
-/

namespace A246050.P18304780382791160055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246049 (Nat.choose (2 * n + 1) 2 + n)

end

end A246050.P18304780382791160055

/-! ## A246050.P9800547965032316103

`A243098(∑[4*n])`
-/

namespace A246050.P9800547965032316103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243098 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A246050.P9800547965032316103

/-! ## A246050.P9387393346641426068

`A246049(∑[4*n])`
-/

namespace A246050.P9387393346641426068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246049 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A246050.P9387393346641426068

/-!
# A246051: Triangle read by rows: numerator of h(n-k)*h(k)/h(n) where h(x) = zeta(2*x)*(4^x-2), 0<=k<=n.

The programs for A246051, there is no canonical definition to state claims against.
-/

/-! ## A246051.P244547601556947804

`A000124(A157221(n))-A008458(A299904(n))`
-/

namespace A246051.P244547601556947804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A157221 n).toNat - A008458 (A299904 n).toNat

end

end A246051.P244547601556947804

/-! ## A246051.P16808447501755016316

`A137754(∏{p}[n+1, lcm(#, n+1)])^(∑{d}[n+1, (n-#)%2]+1)`
-/

namespace A246051.P16808447501755016316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137754 (∏ p ∈ Nat.primeFactors (f1 n), Nat.lcm p (n + 1)) : ℚ) ^ (∑ d ∈ Nat.divisors (f2 n), Int.tmod ((n : ℤ) - (d : ℤ)) 2 + 1 : ℤ)

end

end A246051.P16808447501755016316

/-! ## A246051.P9774576230879931230

`A330773(A112556(n+1))`
-/

namespace A246051.P9774576230879931230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330773 (A112556 (n + 1)).toNat

end

end A246051.P9774576230879931230

/-! ## A246051.P10549843556863204613

`A318405(A182779(n+1))`
-/

namespace A246051.P10549843556863204613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318405 (A182779 (n + 1)).toNat

end

end A246051.P10549843556863204613

/-! ## A246051.P7966061147501779717

`A337375(A002805(n+2))`
-/

namespace A246051.P7966061147501779717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337375 (A002805 (n + 2)).toNat

end

end A246051.P7966061147501779717

/-!
# A246052: Triangle read by rows: denominator of h(n-k)*h(k)/h(n) where h(x) = zeta(2*x)*(4^x-2), 0<=k<=n.

The programs for A246052, there is no canonical definition to state claims against.
-/

/-! ## A246052.P8766489735801642788

`A157638(A157221(n))+A132044(n)`
-/

namespace A246052.P8766489735801642788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157638 (A157221 n).toNat + A132044 n

end

end A246052.P8766489735801642788

/-! ## A246052.P16047789562085126975

`A038208(A157221(n))-A051204(A007318(n))`
-/

namespace A246052.P16047789562085126975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038208 (A157221 n).toNat - A051204 (A007318 n).toNat

end

end A246052.P16047789562085126975

/-! ## A246052.P15177492178694086738

`A040952(A361435(n+2))`
-/

namespace A246052.P15177492178694086738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040952 (A361435 (n + 2)).toNat

end

end A246052.P15177492178694086738

/-! ## A246052.P8261478262847946465

`A382988(A099594(n)%A060364(n+1))`
-/

namespace A246052.P8261478262847946465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382988 (Int.tmod (A099594 n) (A060364 (n + 1))).toNat

end

end A246052.P8261478262847946465

/-! ## A246052.P4302681306279564048

`A246053(A113983(n)%A358927(3*n))`
-/

namespace A246052.P4302681306279564048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246053 (Int.tmod (A113983 n) (A358927 (3 * n))).toNat

end

end A246052.P4302681306279564048

/-!
# A246053: The denominator of h(n-k)*h(k)/h(n) where h(x) = zeta(2*x)*(4^x-2) and k = floor(n/2).

The programs for A246053, there is no canonical definition to state claims against.
-/

/-! ## A246053.P8925612049570126289

`A246052(C(n+1, 2)+floor(n/2))`
-/

namespace A246053.P8925612049570126289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246052 ((Nat.choose (n + 1) 2 : ℤ) + ⌊(n : ℚ) / 2⌋).toNat

end

end A246053.P8925612049570126289

/-! ## A246053.P12307927112772283940

`A246052(∑[or(1, n)]-1)`
-/

namespace A246053.P12307927112772283940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246052 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A246053.P12307927112772283940

/-!
# A246056: G.f.: Sum_{n>=0} x^n / (1-2*x)^(2*n+1) * [Sum_{k=0..n} C(n,k)^2 * 2^k * x^k] * [Sum_{k=0..n} C(n,k)^2 * 3^k * x^k].

The programs for A246056, there is no canonical definition to state claims against.
-/

/-! ## A246056.P10681599565020263728

`floor(A001951(7^n+n+6)/5)`
-/

namespace A246056.P10681599565020263728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001951 (7 ^ n + (n + 6)) : ℚ) / 5⌋

end

end A246056.P10681599565020263728

/-!
# A246057: a(n) = (5*10^n - 2)/3.

The programs for A246057, the canonical program `A246057.P16563114375445679463` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246057 has offset 0).

The definition of A246057 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A246057.anchor (n : ℕ) : (A246057 n : ℚ) = ((5 * 10 ^ n : ℤ) - 2 : ℚ) / 3` in `Proof.A246.A246057`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A246057.P15268826546252927414

`ogf((1+5x)/(1-11x+10x^2))`
-/

namespace A246057.P15268826546252927414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5] [1, -11, 10] n

end

end A246057.P15268826546252927414

namespace A246057

/-- `ogf((1+5x)/(1-11x+10x^2))` -/
def P15268826546252927414.Spec : Prop :=
  ∀ n, P15268826546252927414.a n = A246057 n

end A246057

/-! ## A246057.P16563114375445679463

`(5*10^n-2)/3`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246057

/-- `(5*10^n-2)/3` -/
def P16563114375445679463.Spec : Prop :=
  ∀ n, P16563114375445679463.a n = (A246057 n : ℚ)

end A246057

/-! ## A246057.P2452528177243968643

`10*a(n-1)+6` with `a(0)=1`
-/

namespace A246057.P2452528177243968643
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + 6

end

end A246057.P2452528177243968643

namespace A246057

/-- `10*a(n-1)+6` -/
def P2452528177243968643.Spec : Prop :=
  ∀ n, (P2452528177243968643.a n : ℤ) = A246057 n

end A246057

/-! ## A246057.P7888854804699889781

`record[6+10*T(n-1,k)]` with `a(0)=1`
-/

namespace A246057.P7888854804699889781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 + 10 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246057.P7888854804699889781

namespace A246057

/-- `record[6+10*T(n-1,k)]` -/
def P7888854804699889781.Spec : Prop :=
  ∀ n, (P7888854804699889781.a n : ℤ) = A246057 n

end A246057

/-! ## A246057.P2657660249036290844

`∑[10*a(n-1)]` with `a(0)=1, a(1)=15`
-/

namespace A246057.P2657660249036290844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 15] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246057.P2657660249036290844

namespace A246057

/-- `∑[10*a(n-1)]` -/
def P2657660249036290844.Spec : Prop :=
  ∀ n, (P2657660249036290844.a n : ℤ) = A246057 n

end A246057

/-! ## A246057.P2884364598699129905

`6-floor(-(10*a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A246057.P2884364598699129905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 - (-(10 * a (n - 1)))

end

end A246057.P2884364598699129905

namespace A246057

/-- `6-floor(-(10*a(n-1)))` -/
def P2884364598699129905.Spec : Prop :=
  ∀ n, P2884364598699129905.a n = A246057 n

end A246057

/-! ## A246057.P1611292575521310164

`6-ceil(-(10*a(n-1)))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A246057.P1611292575521310164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 - (-(10 * a (n - 1)))

end

end A246057.P1611292575521310164

namespace A246057

/-- `6-ceil(-(10*a(n-1)))` -/
def P1611292575521310164.Spec : Prop :=
  ∀ n, P1611292575521310164.a n = A246057 n

end A246057

/-! ## A246057.P7400329173387593165

`A126109(n)-1`
-/

namespace A246057.P7400329173387593165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126109 n - 1

end

end A246057.P7400329173387593165

namespace A246057

/-- `A126109(n)-1` -/
def P7400329173387593165.Spec : Prop :=
  ∀ n, P7400329173387593165.a n = A246057 n

end A246057

/-! ## A246057.P16963873998484215487

`A173712(Δ[n²])`
-/

namespace A246057.P16963873998484215487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173712 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A246057.P16963873998484215487

namespace A246057

/-- `A173712(Δ[n²])` -/
def P16963873998484215487.Spec : Prop :=
  ∀ n, P16963873998484215487.a n = A246057 n

end A246057

/-! ## A246057.P5570959393913048732

`3*A002279(n)+1`
-/

namespace A246057.P5570959393913048732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002279 n + 1

end

end A246057.P5570959393913048732

namespace A246057

/-- `3*A002279(n)+1` -/
def P5570959393913048732.Spec : Prop :=
  ∀ n, P5570959393913048732.a n = A246057 n

end A246057

/-! ## A246057.P15175470037627035270

`A086576(n)/3+1`
-/

namespace A246057.P15175470037627035270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086576 n : ℚ) / 3 + 1

end

end A246057.P15175470037627035270

namespace A246057

/-- `A086576(n)/3+1` -/
def P15175470037627035270.Spec : Prop :=
  ∀ n, P15175470037627035270.a n = (A246057 n : ℚ)

end A246057

/-! ## A246057.P13983997594351842445

`5*A002277(n)+1`
-/

namespace A246057.P13983997594351842445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A002277 n + 1

end

end A246057.P13983997594351842445

namespace A246057

/-- `5*A002277(n)+1` -/
def P13983997594351842445.Spec : Prop :=
  ∀ n, P13983997594351842445.a n = A246057 n

end A246057

/-! ## A246057.P12702685796800987946

`3*A093142(n)-2`
-/

namespace A246057.P12702685796800987946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A093142 n - 2

end

end A246057.P12702685796800987946

namespace A246057

/-- `3*A093142(n)-2` -/
def P12702685796800987946.Spec : Prop :=
  ∀ n, P12702685796800987946.a n = A246057 n

end A246057

/-! ## A246057.P15310284092440925572

`A199685(n)/3-1`
-/

namespace A246057.P15310284092440925572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199685 n : ℚ) / 3 - 1

end

end A246057.P15310284092440925572

namespace A246057

/-- `A199685(n)/3-1` -/
def P15310284092440925572.Spec : Prop :=
  ∀ n, P15310284092440925572.a n = (A246057 n : ℚ)

end A246057

/-! ## A246057.P2090365313319888104

`3*A178769(n)-5`
-/

namespace A246057.P2090365313319888104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A178769 n - 5

end

end A246057.P2090365313319888104

namespace A246057

/-- `3*A178769(n)-5` -/
def P2090365313319888104.Spec : Prop :=
  ∀ n, P2090365313319888104.a n = A246057 n

end A246057

/-! ## A246057.P11932084850299316647

`5*A093137(n)-4`
-/

namespace A246057.P11932084850299316647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A093137 n - 4

end

end A246057.P11932084850299316647

namespace A246057

/-- `5*A093137(n)-4` -/
def P11932084850299316647.Spec : Prop :=
  ∀ n, P11932084850299316647.a n = A246057 n

end A246057

/-! ## A246057.P4995759859939257953

`10^n+A002280(n)`
-/

namespace A246057.P4995759859939257953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + A002280 n

end

end A246057.P4995759859939257953

namespace A246057

/-- `10^n+A002280(n)` -/
def P4995759859939257953.Spec : Prop :=
  ∀ n, P4995759859939257953.a n = A246057 n

end A246057

/-! ## A246057.P15169910404387108196

`A002279(n)+A000042(n+1)`
-/

namespace A246057.P15169910404387108196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002279 n + A000042 (n + 1)

end

end A246057.P15169910404387108196

namespace A246057

/-- `A002279(n)+A000042(n+1)` -/
def P15169910404387108196.Spec : Prop :=
  ∀ n, P15169910404387108196.a n = A246057 n

end A246057

/-! ## A246057.P514840943808466059

`A002279(n)+A002275(n+1)`
-/

namespace A246057.P514840943808466059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002279 n + A002275 (n + 1)

end

end A246057.P514840943808466059

namespace A246057

/-- `A002279(n)+A002275(n+1)` -/
def P514840943808466059.Spec : Prop :=
  ∀ n, P514840943808466059.a n = A246057 n

end A246057

/-! ## A246057.P7139122707481279250

`A094627(2*n)+A094626(2*n)`
-/

namespace A246057.P7139122707481279250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094627 (2 * n) + A094626 (2 * n)

end

end A246057.P7139122707481279250

namespace A246057

/-- `A094627(2*n)+A094626(2*n)` -/
def P7139122707481279250.Spec : Prop :=
  ∀ n, P7139122707481279250.a n = A246057 n

end A246057

/-!
# A246058: a(n) = (16*10^n - 7)/9.

The programs for A246058, the canonical program `A246058.P13217944311226156159` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246058 has offset 0).

The definition of A246058 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(16*10^n-7)/9` (program `A246058.P13296102433562048326`, by `A246058.P13296102433562048326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A246058.P1961531853214804404

`ogf((1+6x)/(1-11x+10x^2))`
-/

namespace A246058.P1961531853214804404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -11, 10] n

end

end A246058.P1961531853214804404

namespace A246058

/-- `ogf((1+6x)/(1-11x+10x^2))` -/
def P1961531853214804404.Spec : Prop :=
  ∀ n, P1961531853214804404.a n = A246058 n

/-- Found by the tactic `generating_function`. -/
theorem P1961531853214804404.correct : P1961531853214804404.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246058, Nat.add_sub_cancel, A246058.P1961531853214804404.a, A246058.P13217944311226156159.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A246058

/-! ## A246058.P13217944311226156159

`11*a(n-1)-10*a(n-2)` with `a(0)=1, a(1)=17`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246058

/-- `11*a(n-1)-10*a(n-2)` -/
def P13217944311226156159.Spec : Prop :=
  ∀ n, P13217944311226156159.a n = A246058 n

theorem P13217944311226156159.correct : P13217944311226156159.Spec := by
  intro n
  simp only [A246058]

end A246058

/-! ## A246058.P13296102433562048326

`(16*10^n-7)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246058.P13296102433562048326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((16 * 10 ^ n : ℤ) - 7 : ℚ) / 9

end

end A246058.P13296102433562048326

namespace A246058

/-- `(16*10^n-7)/9` -/
def P13296102433562048326.Spec : Prop :=
  ∀ n, P13296102433562048326.a n = (A246058 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13296102433562048326.correct : P13296102433562048326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A246058, Nat.add_sub_cancel, A246058.P13296102433562048326.a, A246058.P13217944311226156159.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A246058, Nat.add_sub_cancel, A246058.P13296102433562048326.a, A246058.P13217944311226156159.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A246058

/-! ## A246058.P17260745486561245120

`record[7+10*T(n-1,k-1)]` with `a(0)=1, a(1)=0`
-/

namespace A246058.P17260745486561245120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  7 + 10 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246058.P17260745486561245120

namespace A246058

/-- `record[7+10*T(n-1,k-1)]` -/
def P17260745486561245120.Spec : Prop :=
  ∀ n, (P17260745486561245120.a n : ℤ) = A246058 n

end A246058

/-! ## A246058.P2866032747949406752

`7+10*a(n-1)` with `a(0)=1`
-/

namespace A246058.P2866032747949406752
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  7 + 10 * a (n - 1)

end

end A246058.P2866032747949406752

namespace A246058

/-- `7+10*a(n-1)` -/
def P2866032747949406752.Spec : Prop :=
  ∀ n, (P2866032747949406752.a n : ℤ) = A246058 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2866032747949406752.correct : P2866032747949406752.Spec := by
  sequence_tactic Tactics.keepers_merged [A246058] [A246058.P2866032747949406752.a, A246058.P13217944311226156159.a] []

end A246058

/-! ## A246058.P11276866639567230401

`lcm(10, a(n-1))+7` with `a(0)=1`
-/

namespace A246058.P11276866639567230401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 10 (a (n - 1)) + 7

end

end A246058.P11276866639567230401

namespace A246058

/-- `lcm(10, a(n-1))+7` -/
def P11276866639567230401.Spec : Prop :=
  ∀ n, (P11276866639567230401.a n : ℤ) = A246058 n

end A246058

/-! ## A246058.P5949620084987181293

`xor(27, 10*a(n-1))` with `a(0)=1`
-/

namespace A246058.P5949620084987181293
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 27 (10 * a (n - 1))

end

end A246058.P5949620084987181293

namespace A246058

/-- `xor(27, 10*a(n-1))` -/
def P5949620084987181293.Spec : Prop :=
  ∀ n, (P5949620084987181293.a n : ℤ) = A246058 n

end A246058

/-! ## A246058.P6283528724914874597

`∑[10*a(n-1)]` with `a(0)=1, a(1)=16`
-/

namespace A246058.P6283528724914874597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246058.P6283528724914874597

namespace A246058

/-- `∑[10*a(n-1)]` -/
def P6283528724914874597.Spec : Prop :=
  ∀ n, (P6283528724914874597.a n : ℤ) = A246058 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6283528724914874597.correct : P6283528724914874597.Spec := by
  sequence_tactic Tactics.keepers_merged [A246058] [A246058.P6283528724914874597.f1, A246058.P6283528724914874597.a, A246058.P13217944311226156159.a] []

end A246058

/-! ## A246058.P8605295405818315885

`7-floor(-(10*a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A246058.P8605295405818315885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  7 - (-(10 * a (n - 1)))

end

end A246058.P8605295405818315885

namespace A246058

/-- `7-floor(-(10*a(n-1)))` -/
def P8605295405818315885.Spec : Prop :=
  ∀ n, P8605295405818315885.a n = A246058 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8605295405818315885.correct : P8605295405818315885.Spec := by
  sequence_tactic Tactics.keepers_merged [A246058] [A246058.P8605295405818315885.a, A246058.P13217944311226156159.a] []

end A246058

/-! ## A246058.P14568239984675332131

`7-ceil(-(10*a(n-1)))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A246058.P14568239984675332131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  7 - (-(10 * a (n - 1)))

end

end A246058.P14568239984675332131

namespace A246058

/-- `7-ceil(-(10*a(n-1)))` -/
def P14568239984675332131.Spec : Prop :=
  ∀ n, P14568239984675332131.a n = A246058 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14568239984675332131.correct : P14568239984675332131.Spec := by
  sequence_tactic Tactics.keepers_merged [A246058] [A246058.P14568239984675332131.a, A246058.P13217944311226156159.a] []

end A246058

/-! ## A246058.P15026652962440110317

`2*A002282(n)+1`
-/

namespace A246058.P15026652962440110317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002282 n + 1

end

end A246058.P15026652962440110317

namespace A246058

/-- `2*A002282(n)+1` -/
def P15026652962440110317.Spec : Prop :=
  ∀ n, P15026652962440110317.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15026652962440110317.correct : P15026652962440110317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P15026652962440110317.a, A246058.P13217944311226156159.a] [A002282, A002282.P11594694327652366288.a]

end A246058

/-! ## A246058.P5353799598282278937

`2*A059482(n)-1`
-/

namespace A246058.P5353799598282278937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A059482 n - 1

end

end A246058.P5353799598282278937

namespace A246058

/-- `2*A059482(n)-1` -/
def P5353799598282278937.Spec : Prop :=
  ∀ n, P5353799598282278937.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5353799598282278937.correct : P5353799598282278937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P5353799598282278937.a, A246058.P13217944311226156159.a] [A059482, A059482.P3144517274054644298.a]

end A246058

/-! ## A246058.P16750700735562809159

`4*A002278(n)+1`
-/

namespace A246058.P16750700735562809159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002278 n + 1

end

end A246058.P16750700735562809159

namespace A246058

/-- `4*A002278(n)+1` -/
def P16750700735562809159.Spec : Prop :=
  ∀ n, P16750700735562809159.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16750700735562809159.correct : P16750700735562809159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P16750700735562809159.a, A246058.P13217944311226156159.a] [A002278, A002278.P8453858393094762641.a]

end A246058

/-! ## A246058.P686623228235374694

`4*A093140(n)-3`
-/

namespace A246058.P686623228235374694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A093140 n - 3

end

end A246058.P686623228235374694

namespace A246058

/-- `4*A093140(n)-3` -/
def P686623228235374694.Spec : Prop :=
  ∀ n, P686623228235374694.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P686623228235374694.correct : P686623228235374694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P686623228235374694.a, A246058.P13217944311226156159.a] [A093140, A093140.P6519660077975942834.a]

end A246058

/-! ## A246058.P11479164663178341003

`8*A002276(n)+1`
-/

namespace A246058.P11479164663178341003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A002276 n + 1

end

end A246058.P11479164663178341003

namespace A246058

/-- `8*A002276(n)+1` -/
def P11479164663178341003.Spec : Prop :=
  ∀ n, P11479164663178341003.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11479164663178341003.correct : P11479164663178341003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P11479164663178341003.a, A246058.P13217944311226156159.a] [A002276, A002276.P5858072646950609456.a]

end A246058

/-! ## A246058.P5467057723657937983

`10^n+A002281(n)`
-/

namespace A246058.P5467057723657937983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + A002281 n

end

end A246058.P5467057723657937983

namespace A246058

/-- `10^n+A002281(n)` -/
def P5467057723657937983.Spec : Prop :=
  ∀ n, P5467057723657937983.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5467057723657937983.correct : P5467057723657937983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P5467057723657937983.a, A246058.P13217944311226156159.a] [A002281, A002281.P10588741059418973815.a]

end A246058

/-! ## A246058.P9439547535644661977

`ceil(A173810(n+1)/5)`
-/

namespace A246058.P9439547535644661977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A173810 (n + 1) : ℚ) / 5⌉

end

end A246058.P9439547535644661977

namespace A246058

/-- `ceil(A173810(n+1)/5)` -/
def P9439547535644661977.Spec : Prop :=
  ∀ n, P9439547535644661977.a n = A246058 n

end A246058

/-! ## A246058.P16822374071324720524

`ceil(A173811(n+1)/5)`
-/

namespace A246058.P16822374071324720524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A173811 (n + 1) : ℚ) / 5⌉

end

end A246058.P16822374071324720524

namespace A246058

/-- `ceil(A173811(n+1)/5)` -/
def P16822374071324720524.Spec : Prop :=
  ∀ n, P16822374071324720524.a n = A246058 n

end A246058

/-! ## A246058.P3376834594921652970

`∑[2*A346178(n)]-1`
-/

namespace A246058.P3376834594921652970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A346178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A246058.P3376834594921652970

namespace A246058

/-- `∑[2*A346178(n)]-1` -/
def P3376834594921652970.Spec : Prop :=
  ∀ n, P3376834594921652970.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3376834594921652970.correct : P3376834594921652970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P3376834594921652970.f1, A246058.P3376834594921652970.a, A246058.P13217944311226156159.a] [A346178, A346178.P3119445699311968599.a]

end A246058

/-! ## A246058.P13243965613238885881

`2*A328333(2*n)-1`
-/

namespace A246058.P13243965613238885881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A328333 (2 * n) - 1

end

end A246058.P13243965613238885881

namespace A246058

/-- `2*A328333(2*n)-1` -/
def P13243965613238885881.Spec : Prop :=
  ∀ n, P13243965613238885881.a n = A246058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13243965613238885881.correct : P13243965613238885881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246058] [A246058.P13243965613238885881.a, A246058.P13217944311226156159.a] [A328333, A328333.P10370767128941257601.a]

end A246058

/-!
# A246059: a(n) = (17*10^n - 8)/9.

The programs for A246059, the canonical program `A246059.P1142671869658676137` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246059 has offset 0).

The definition of A246059 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(17*10^n-8)/9` (program `A246059.P10854167376403499442`, by `A246059.P10854167376403499442.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A246059.P1476505021850343197

`ogf((1+7x)/(1-11x+10x^2))`
-/

namespace A246059.P1476505021850343197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, -11, 10] n

end

end A246059.P1476505021850343197

namespace A246059

/-- `ogf((1+7x)/(1-11x+10x^2))` -/
def P1476505021850343197.Spec : Prop :=
  ∀ n, P1476505021850343197.a n = A246059 n

/-- Found by the tactic `generating_function`. -/
theorem P1476505021850343197.correct : P1476505021850343197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246059, Nat.add_sub_cancel, A246059.P1476505021850343197.a, A246059.P1142671869658676137.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A246059

/-! ## A246059.P1142671869658676137

`11*a(n-1)-10*a(n-2)` with `a(0)=1, a(1)=18`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246059

/-- `11*a(n-1)-10*a(n-2)` -/
def P1142671869658676137.Spec : Prop :=
  ∀ n, P1142671869658676137.a n = A246059 n

theorem P1142671869658676137.correct : P1142671869658676137.Spec := by
  intro n
  simp only [A246059]

end A246059

/-! ## A246059.P10854167376403499442

`(17*10^n-8)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A246059.P10854167376403499442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((17 * 10 ^ n : ℤ) - 8 : ℚ) / 9

end

end A246059.P10854167376403499442

namespace A246059

/-- `(17*10^n-8)/9` -/
def P10854167376403499442.Spec : Prop :=
  ∀ n, P10854167376403499442.a n = (A246059 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10854167376403499442.correct : P10854167376403499442.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A246059, Nat.add_sub_cancel, A246059.P10854167376403499442.a, A246059.P1142671869658676137.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A246059, Nat.add_sub_cancel, A246059.P10854167376403499442.a, A246059.P1142671869658676137.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A246059

/-! ## A246059.P4478122416109483681

`8+10*a(n-1)` with `a(0)=1`
-/

namespace A246059.P4478122416109483681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  8 + 10 * a (n - 1)

end

end A246059.P4478122416109483681

namespace A246059

/-- `8+10*a(n-1)` -/
def P4478122416109483681.Spec : Prop :=
  ∀ n, (P4478122416109483681.a n : ℤ) = A246059 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4478122416109483681.correct : P4478122416109483681.Spec := by
  sequence_tactic Tactics.keepers_merged [A246059] [A246059.P4478122416109483681.a, A246059.P1142671869658676137.a] []

end A246059

/-! ## A246059.P16240934296941846324

`∑[10*a(n-1)]` with `a(0)=1, a(1)=17`
-/

namespace A246059.P16240934296941846324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 17] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246059.P16240934296941846324

namespace A246059

/-- `∑[10*a(n-1)]` -/
def P16240934296941846324.Spec : Prop :=
  ∀ n, (P16240934296941846324.a n : ℤ) = A246059 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16240934296941846324.correct : P16240934296941846324.Spec := by
  sequence_tactic Tactics.keepers_merged [A246059] [A246059.P16240934296941846324.f1, A246059.P16240934296941846324.a, A246059.P1142671869658676137.a] []

end A246059

/-! ## A246059.P1952803972373546327

`A117727(3*n)`
-/

namespace A246059.P1952803972373546327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117727 (3 * n)

end

end A246059.P1952803972373546327

namespace A246059

/-- `A117727(3*n)` -/
def P1952803972373546327.Spec : Prop :=
  ∀ n, P1952803972373546327.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1952803972373546327.correct : P1952803972373546327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P1952803972373546327.a, A246059.P1142671869658676137.a] [A117727, A117727.P15651424840382473038.a]

end A246059

/-! ## A246059.P2934047525630606143

`A216261(7*n+2)`
-/

namespace A246059.P2934047525630606143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216261 (7 * n + 2)

end

end A246059.P2934047525630606143

namespace A246059

/-- `A216261(7*n+2)` -/
def P2934047525630606143.Spec : Prop :=
  ∀ n, P2934047525630606143.a n = A246059 n

end A246059

/-! ## A246059.P16271410294540526304

`10^n+A002282(n)`
-/

namespace A246059.P16271410294540526304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + A002282 n

end

end A246059.P16271410294540526304

namespace A246059

/-- `10^n+A002282(n)` -/
def P16271410294540526304.Spec : Prop :=
  ∀ n, P16271410294540526304.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16271410294540526304.correct : P16271410294540526304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P16271410294540526304.a, A246059.P1142671869658676137.a] [A002282, A002282.P11594694327652366288.a]

end A246059

/-! ## A246059.P5625585533669835723

`A099915(n)+A002277(n)`
-/

namespace A246059.P5625585533669835723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099915 n + A002277 n

end

end A246059.P5625585533669835723

namespace A246059

/-- `A099915(n)+A002277(n)` -/
def P5625585533669835723.Spec : Prop :=
  ∀ n, P5625585533669835723.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5625585533669835723.correct : P5625585533669835723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P5625585533669835723.a, A246059.P1142671869658676137.a] [A002277, A002277.P12879065700277818312.a, A099915, A099915.P11001530572344404724.a]

end A246059

/-! ## A246059.P1962573018313617833

`A002281(n)+A000042(n+1)`
-/

namespace A246059.P1962573018313617833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002281 n + A000042 (n + 1)

end

end A246059.P1962573018313617833

namespace A246059

/-- `A002281(n)+A000042(n+1)` -/
def P1962573018313617833.Spec : Prop :=
  ∀ n, P1962573018313617833.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1962573018313617833.correct : P1962573018313617833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P1962573018313617833.a, A246059.P1142671869658676137.a] [A000042, A000042.P15089885815703470759.a, A002281, A002281.P10588741059418973815.a]

end A246059

/-! ## A246059.P260259678170884674

`A002281(n)+A002275(n+1)`
-/

namespace A246059.P260259678170884674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002281 n + A002275 (n + 1)

end

end A246059.P260259678170884674

namespace A246059

/-- `A002281(n)+A002275(n+1)` -/
def P260259678170884674.Spec : Prop :=
  ∀ n, P260259678170884674.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P260259678170884674.correct : P260259678170884674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P260259678170884674.a, A246059.P1142671869658676137.a] [A002275, A002275.P11331712682657475845.a, A002281, A002281.P10588741059418973815.a]

end A246059

/-! ## A246059.P14653137798550693532

`A067272(n+1)-A002275(n)`
-/

namespace A246059.P14653137798550693532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067272 (n + 1) - A002275 n

end

end A246059.P14653137798550693532

namespace A246059

/-- `A067272(n+1)-A002275(n)` -/
def P14653137798550693532.Spec : Prop :=
  ∀ n, P14653137798550693532.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14653137798550693532.correct : P14653137798550693532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P14653137798550693532.a, A246059.P1142671869658676137.a] [A002275, A002275.P11331712682657475845.a, A067272, A067272.P7660226144984630586.a]

end A246059

/-! ## A246059.P4144884320479558033

`A246058(n)+A098406(n)-2`
-/

namespace A246059.P4144884320479558033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246058 n + (A098406 n - 2)

end

end A246059.P4144884320479558033

namespace A246059

/-- `A246058(n)+A098406(n)-2` -/
def P4144884320479558033.Spec : Prop :=
  ∀ n, P4144884320479558033.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4144884320479558033.correct : P4144884320479558033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P4144884320479558033.a, A246059.P1142671869658676137.a] [A098406, A098406.P16729558480417905386.a, A246058, A246058.P13217944311226156159.a]

end A246059

/-! ## A246059.P13164772426998730882

`A246058(n)+A002276(n)/2`
-/

namespace A246059.P13164772426998730882
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246058 n : ℚ) + (A002276 n : ℚ) / 2

end

end A246059.P13164772426998730882

namespace A246059

/-- `A246058(n)+A002276(n)/2` -/
def P13164772426998730882.Spec : Prop :=
  ∀ n, P13164772426998730882.a n = (A246059 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13164772426998730882.correct : P13164772426998730882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P13164772426998730882.a, A246059.P1142671869658676137.a] [A002276, A002276.P5858072646950609456.a, A246058, A246058.P13217944311226156159.a]

end A246059

/-! ## A246059.P9525376869061165618

`A246058(n)+A002277(n)/3`
-/

namespace A246059.P9525376869061165618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246058 n : ℚ) + (A002277 n : ℚ) / 3

end

end A246059.P9525376869061165618

namespace A246059

/-- `A246058(n)+A002277(n)/3` -/
def P9525376869061165618.Spec : Prop :=
  ∀ n, P9525376869061165618.a n = (A246059 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9525376869061165618.correct : P9525376869061165618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P9525376869061165618.a, A246059.P1142671869658676137.a] [A002277, A002277.P12879065700277818312.a, A246058, A246058.P13217944311226156159.a]

end A246059

/-! ## A246059.P6271965487256505876

`A246058(n)+A002283(n)/9`
-/

namespace A246059.P6271965487256505876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246058 n : ℚ) + (A002283 n : ℚ) / 9

end

end A246059.P6271965487256505876

namespace A246059

/-- `A246058(n)+A002283(n)/9` -/
def P6271965487256505876.Spec : Prop :=
  ∀ n, P6271965487256505876.a n = (A246059 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6271965487256505876.correct : P6271965487256505876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P6271965487256505876.a, A246059.P1142671869658676137.a] [A002283, A002283.P2252111154706607536.a, A246058, A246058.P13217944311226156159.a]

end A246059

/-! ## A246059.P9852919656535622543

`∑[Δ[A093138(n)]-A011557(n)]`
-/

namespace A246059.P9852919656535622543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093138 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A011557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246059.P9852919656535622543

namespace A246059

/-- `∑[Δ[A093138(n)]-A011557(n)]` -/
def P9852919656535622543.Spec : Prop :=
  ∀ n, P9852919656535622543.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9852919656535622543.correct : P9852919656535622543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P9852919656535622543.f2, A246059.P9852919656535622543.f1, A246059.P9852919656535622543.a, A246059.P1142671869658676137.a] [A011557, A011557.P11220211478167790856.a, A093138, A093138.P3564856560100504317.a]

end A246059

/-! ## A246059.P7611395563947610234

`∑[A093136(n+1)-A093138(n)]`
-/

namespace A246059.P7611395563947610234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093136 (n + 1) - A093138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246059.P7611395563947610234

namespace A246059

/-- `∑[A093136(n+1)-A093138(n)]` -/
def P7611395563947610234.Spec : Prop :=
  ∀ n, P7611395563947610234.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7611395563947610234.correct : P7611395563947610234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P7611395563947610234.f1, A246059.P7611395563947610234.a, A246059.P1142671869658676137.a] [A093136, A093136.P5013562672639239419.a, A093138, A093138.P3564856560100504317.a]

end A246059

/-! ## A246059.P12738612057586967993

`A337099(2*(n+1))+A002281(n)`
-/

namespace A246059.P12738612057586967993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337099 (2 * (n + 1)) + A002281 n

end

end A246059.P12738612057586967993

namespace A246059

/-- `A337099(2*(n+1))+A002281(n)` -/
def P12738612057586967993.Spec : Prop :=
  ∀ n, P12738612057586967993.a n = A246059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12738612057586967993.correct : P12738612057586967993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246059] [A246059.P12738612057586967993.a, A246059.P1142671869658676137.a] [A002281, A002281.P10588741059418973815.a, A337099, A337099.P1669014588285810096.a]

end A246059

/-! ## A246059.P6815232379751288628

`A002275(n)+A246057(n)+A002275(n)`
-/

namespace A246059.P6815232379751288628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n + (A246057 n + A002275 n)

end

end A246059.P6815232379751288628

namespace A246059

/-- `A002275(n)+A246057(n)+A002275(n)` -/
def P6815232379751288628.Spec : Prop :=
  ∀ n, P6815232379751288628.a n = A246059 n

end A246059

/-!
# A246062: G.f.: sqrt( (1 + sqrt(1+8*x)) / (1 + sqrt(1-8*x)) ).

The programs for A246062, the canonical program `A246062.P4162383363487901360` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246062 has offset 0).

The definition of A246062 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246062.P4162383363487901360

`abs(A193618(n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A246062

/-- `abs(A193618(n))` -/
def P4162383363487901360.Spec : Prop :=
  ∀ n, P4162383363487901360.a n = A246062 n

theorem P4162383363487901360.correct : P4162383363487901360.Spec := by
  intro n
  simp only [A246062]

end A246062

/-! ## A246062.P13745313829157736216

`abs(A104565(A004273(n)))`
-/

namespace A246062.P13745313829157736216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104565 (A004273 n).toNat|

end

end A246062.P13745313829157736216

namespace A246062

/-- `abs(A104565(A004273(n)))` -/
def P13745313829157736216.Spec : Prop :=
  ∀ n, P13745313829157736216.a n = A246062 n

end A246062

/-! ## A246062.P14330748472013704829

`lcm(A099837(n), A193618(n))`
-/

namespace A246062.P14330748472013704829
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A099837 n) (A193618 n)

end

end A246062.P14330748472013704829

namespace A246062

/-- `lcm(A099837(n), A193618(n))` -/
def P14330748472013704829.Spec : Prop :=
  ∀ n, (P14330748472013704829.a n : ℤ) = A246062 n

end A246062

/-! ## A246062.P13530233476614454077

`abs(A104565(record[A006369(n)]))`
-/

namespace A246062.P13530233476614454077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006369 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104565 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat|

end

end A246062.P13530233476614454077

namespace A246062

/-- `abs(A104565(record[A006369(n)]))` -/
def P13530233476614454077.Spec : Prop :=
  ∀ n, P13530233476614454077.a n = A246062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13530233476614454077.correct : P13530233476614454077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A246062] [A246062.P13530233476614454077.f1, A246062.P13530233476614454077.a, A246062.P4162383363487901360.a] [A006369, A006369.P842576174392056214.a, A104565, A104565.P857509059757385936.a, A193618, A193618.P1773305954526124744.f1, A193618.P1773305954526124744.a, A033999, A033999.P17703899380244199787.a]

end A246062

/-! ## A246062.P3838032602205754631

`abs(A104565(record[A026741(n)]))`
-/

namespace A246062.P3838032602205754631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104565 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat|

end

end A246062.P3838032602205754631

namespace A246062

/-- `abs(A104565(record[A026741(n)]))` -/
def P3838032602205754631.Spec : Prop :=
  ∀ n, P3838032602205754631.a n = A246062 n

end A246062

/-! ## A246062.P2824569868624024395

`gcd(A104565(A004273(n)), A193618(n))`
-/

namespace A246062.P2824569868624024395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A104565 (A004273 n).toNat) (A193618 n)

end

end A246062.P2824569868624024395

namespace A246062

/-- `gcd(A104565(A004273(n)), A193618(n))` -/
def P2824569868624024395.Spec : Prop :=
  ∀ n, (P2824569868624024395.a n : ℤ) = A246062 n

end A246062

/-! ## A246062.P16437431907606582074

`lcm(A048896(n), A104565(A004273(n)))`
-/

namespace A246062.P16437431907606582074
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A048896 n) (A104565 (A004273 n).toNat)

end

end A246062.P16437431907606582074

namespace A246062

/-- `lcm(A048896(n), A104565(A004273(n)))` -/
def P16437431907606582074.Spec : Prop :=
  ∀ n, (P16437431907606582074.a n : ℤ) = A246062 n

end A246062

/-! ## A246062.P254287409606386585

`gcd(A048993((n²+n)/2), A193618(n))`
-/

namespace A246062.P254287409606386585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A048993 (SequenceMachineLib.roundAway ((n ^ 2 + n : ℚ) / 2)).toNat) (A193618 n)

end

end A246062.P254287409606386585

namespace A246062

/-- `gcd(A048993((n²+n)/2), A193618(n))` -/
def P254287409606386585.Spec : Prop :=
  ∀ n, (P254287409606386585.a n : ℤ) = A246062 n

end A246062

/-!
# A246063: First occurrence of n in sequence A112329.

The programs for A246063, there is no canonical definition to state claims against.
-/

/-! ## A246063.P17695920983841551406

`fo[A112329(n+1)]+1`
-/

namespace A246063.P17695920983841551406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112329 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A246063.P17695920983841551406

/-!
# A246064: A variation of the Farey sequence read by rows; the row of order n is defined by the greatest whole numbers less than or equal to the values generated when the numerators of the Farey sequence (order n) are replaced by n itself.

The programs for A246064, there is no canonical definition to state claims against.
-/

/-! ## A246064.P2419106787260900131

`gcd(A000120(A013655(n)), A128628(n+1))`
-/

namespace A246064.P2419106787260900131
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000120 (A013655 n).toNat) (A128628 (n + 1))

end

end A246064.P2419106787260900131

/-! ## A246064.P7165827955675905869

`gcd(A067931(A178803(n+1)), A137734(n))`
-/

namespace A246064.P7165827955675905869
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A067931 (A178803 (n + 1)).toNat) (A137734 n)

end

end A246064.P7165827955675905869

/-! ## A246064.P2639155667288298421

`A091090(A167606(n)+A139597(n))`
-/

namespace A246064.P2639155667288298421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A167606 n + A139597 n).toNat

end

end A246064.P2639155667288298421

/-! ## A246064.P9719185210778547529

`A161789(∑[A193592(n)]^A219347(n))`
-/

namespace A246064.P9719185210778547529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161789 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (A219347 n : ℤ))).toNat

end

end A246064.P9719185210778547529

/-! ## A246064.P14157236888266403364

`A000688(A198585(n+1)+A000292(n))`
-/

namespace A246064.P14157236888266403364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (A198585 (n + 1) + A000292 n).toNat

end

end A246064.P14157236888266403364

/-!
# A246065: a(n) = Sum_{k=0..n} C(n,k)^2 * C(2k,k) / (2k-1), where C(n,k) denotes the binomial coefficient n!/(k!*(n-k)!).

The programs for A246065, the canonical program `A246065.P13478444679739923839` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246065 has offset 0).

The definition of A246065 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246065.P13478444679739923839

`(9*(2*n+1)²*A002893(n)-4*(n+1)²*A002893(n+1))/3`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A246065

/-- `(9*(2*n+1)²*A002893(n)-4*(n+1)²*A002893(n+1))/3` -/
def P13478444679739923839.Spec : Prop :=
  ∀ n, P13478444679739923839.a n = (A246065 n : ℚ)

end A246065

/-! ## A246065.P10884133000249544900

`∑{#}[n, C(n, #)²*C(2*#, #)*1/(2*#-1)]`
-/

namespace A246065.P10884133000249544900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k ^ 2 * Nat.choose (2 * k) k : ℚ) * (1 / ((2 * k : ℤ) - 1 : ℚ))

end

end A246065.P10884133000249544900

namespace A246065

/-- `∑{#}[n, C(n, #)²*C(2*#, #)*1/(2*#-1)]` -/
def P10884133000249544900.Spec : Prop :=
  ∀ n, P10884133000249544900.a n = (A246065 n : ℚ)

end A246065

/-!
# A246066: Least k such that Lppf(k) > Gpf(k) + n, where Lppf(k) is the largest prime power factor of k and Gpf(k) is the greatest prime factor of k.

The programs for A246066, there is no canonical definition to state claims against.
-/

/-! ## A246066.P11654588132226868896

`A246067(∑[char[A246068(n+1)]])`
-/

namespace A246066.P11654588132226868896
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246068 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246067 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A246066.P11654588132226868896

/-!
# A246067: Record values in A246066.

The programs for A246067, there is no canonical definition to state claims against.
-/

/-! ## A246067.P3038538737364116649

`record[A246066(lcm(2, n))]`
-/

namespace A246067.P3038538737364116649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246066 (Nat.lcm 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246067.P3038538737364116649

/-! ## A246067.P5158380898682633834

`A246066(a(n-1)-2)` with `a(0)=4`
-/

namespace A246067.P5158380898682633834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A246066 (a (n - 1) - 2).toNat

end

end A246067.P5158380898682633834

/-! ## A246067.P10985718699136793821

`record[A246066(n)-val(n+1, 2)]`
-/

namespace A246067.P10985718699136793821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246066 n - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246067.P10985718699136793821

/-! ## A246067.P17111456739115450866

`record[A246066(A341166(n))]`
-/

namespace A246067.P17111456739115450866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246066 (A341166 (n + 36)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246067.P17111456739115450866

/-! ## A246067.P14996122525211813924

`∩[A274141(n+1), A378696(n+1)]`
-/

namespace A246067.P14996122525211813924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274141 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246067.P14996122525211813924

/-!
# A246068: Indices of records in A246066.

The programs for A246068, there is no canonical definition to state claims against.
-/

/-! ## A246068.P16684699351105640085

`record[(A306458(n+1)-1)*A258567(n+1)]`
-/

namespace A246068.P16684699351105640085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A306458 (n + 1) - 1) * A258567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P16684699351105640085

/-! ## A246068.P17238086648833220332

`record[A065642(A306458(n+1))-A084371(n+1)]`
-/

namespace A246068.P17238086648833220332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (A306458 (n + 1)).toNat - A084371 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P17238086648833220332

/-! ## A246068.P10220067178723824358

`record[A065642(A306458(n+1))-A258567(n+1)]`
-/

namespace A246068.P10220067178723824358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (A306458 (n + 1)).toNat - A258567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P10220067178723824358

/-! ## A246068.P13467954281075302732

`record[A000961(n+1)-A025473(n+1)]`
-/

namespace A246068.P13467954281075302732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1) - A025473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P13467954281075302732

/-! ## A246068.P8140843204017981447

`record[sqrt(A056798(n+1))-A025473(n+1)]`
-/

namespace A246068.P8140843204017981447
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056798 (n + 1) : ℝ) - (A025473 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P8140843204017981447

/-! ## A246068.P7341759491769570770

`record[A025473(n+1)^A025474(n+1)-A025473(n+1)]`
-/

namespace A246068.P7341759491769570770
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025473 (n + 1) : ℚ) ^ (A025474 (n + 1) : ℤ) - (A025473 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P7341759491769570770

/-! ## A246068.P16259067286728966246

`record[A008475(n+1)-A008472(n+1)]`
-/

namespace A246068.P16259067286728966246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 1) - A008472 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P16259067286728966246

/-! ## A246068.P5846711450944279707

`record[A008475(n+2)-A006530(n+2)]`
-/

namespace A246068.P5846711450944279707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 2) - A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P5846711450944279707

/-! ## A246068.P9112788840088507494

`record[A008475(n+2)-A007947(n+2)]`
-/

namespace A246068.P9112788840088507494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 2) - A007947 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P9112788840088507494

/-! ## A246068.P4102717498072898158

`record[A025475(n+1)-A006530(A025475(n+1))]`
-/

namespace A246068.P4102717498072898158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1) - A006530 (A025475 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P4102717498072898158

/-! ## A246068.P7629983453207335870

`record[A163813(n+1)-A006530(A163813(n+1))]`
-/

namespace A246068.P7629983453207335870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163813 (n + 1) - A006530 (A163813 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246068.P7629983453207335870

/-!
# A246069: Number of maximal classes determined by permutations.

The programs for A246069, there is no canonical definition to state claims against.
-/

/-! ## A246069.P8335474944817903211

`A194061(A130380(n))%(4^n)`
-/

namespace A246069.P8335474944817903211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194061 (A130380 n).toNat) (4 ^ n : ℤ)

end

end A246069.P8335474944817903211

/-! ## A246069.P9519459122055591174

`C(lt[A354226(n+1), 3], A354226(n+1))`
-/

namespace A246069.P9519459122055591174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354226 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) (A354226 (n + 1)).toNat

end

end A246069.P9519459122055591174

/-! ## A246069.P12035787208424182472

`A358475(A266613(n))+A000045(n)`
-/

namespace A246069.P12035787208424182472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358475 (A266613 n).toNat + A000045 n

end

end A246069.P12035787208424182472

/-!
# A246070: Number A(n,k) of endofunctions f on [2n] satisfying f^k(i) = i for all i in [n]; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A246070, there is no canonical definition to state claims against.
-/

/-! ## A246070.P17842095941228928456

`16^a(n-1)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=1, a(4)=2`
-/

namespace A246070.P17842095941228928456
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 4, 1, 2] fun n a =>
  16 ^ a (n - 1)

end

end A246070.P17842095941228928456

/-! ## A246070.P9063607143137746734

`A067480(a(n-1))` with `a(0)=1, a(1)=1, a(2)=4, a(3)=1`
-/

namespace A246070.P9063607143137746734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 1] fun n a =>
  A067480 (a (n - 1)).toNat

end

end A246070.P9063607143137746734

/-!
# A246071: Number of endofunctions f on [2n] satisfying f^n(i) = i for all i in [n].

The programs for A246071, there is no canonical definition to state claims against.
-/

/-! ## A246071.P3017215882710404372

`A246070(∑[4*n])`
-/

namespace A246071.P3017215882710404372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246070 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A246071.P3017215882710404372

/-!
# A246072: Number A(n,k) of permutations p on [2n] satisfying p^k(i) = i for all i in [n]; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A246072, there is no canonical definition to state claims against.
-/

/-! ## A246072.P2551367908098338903

`∏{e}[A175500(3*n+2), #!]!`
-/

namespace A246072.P2551367908098338903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175500 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p))

end

end A246072.P2551367908098338903

/-! ## A246072.P11351461645917805625

`val(A000290(A276722(n)), 2)!`
-/

namespace A246072.P11351461645917805625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A000290 (A276722 n).toNat).toNat 2)

end

end A246072.P11351461645917805625

/-! ## A246072.P17634167458385929800

`A333144(lcm(5, A167707(n+1)))`
-/

namespace A246072.P17634167458385929800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333144 (Int.lcm 5 (A167707 (n + 1)))

end

end A246072.P17634167458385929800

/-! ## A246072.P3173242688624589713

`(A048267(n)%A158405(n+1))!`
-/

namespace A246072.P3173242688624589713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.tmod (A048267 (n + 28)) (A158405 (n + 1))).toNat

end

end A246072.P3173242688624589713

/-! ## A246072.P8437683966422431232

`and(A152278(n+5), A302402(n))!`
-/

namespace A246072.P8437683966422431232
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.land (A152278 (n + 5)) (A302402 n)).toNat

end

end A246072.P8437683966422431232

/-!
# A246073: Number of permutations p on [2n] satisfying p^n(i) = i for all i in [n].

The programs for A246073, there is no canonical definition to state claims against.
-/

/-! ## A246073.P13666039981294721969

`A246072(∑[4*n])`
-/

namespace A246073.P13666039981294721969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246072 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A246073.P13666039981294721969

/-!
# A246074: Paradigm Shift Sequence for a (-4,5) production scheme with replacement.

The programs for A246074, the canonical program `A246074.P9068851162085935245` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246074 has offset 1).

The definition of A246074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246074.P9068851162085935245

`ogf((1+2x+3x^2+4x^3+5x^4+6x^5+5x^6+4x^7+3x^8+2x^9+x^10)/(1-2x^6))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246074

/-- `ogf((1+2x+3x^2+4x^3+5x^4+6x^5+5x^6+4x^7+3x^8+2x^9+x^10)/(1-2x^6))` -/
def P9068851162085935245.Spec : Prop :=
  ∀ n, P9068851162085935245.a n = A246074 (n + 1)

theorem P9068851162085935245.correct : P9068851162085935245.Spec := by
  intro n
  simp only [A246074, Nat.add_sub_cancel]

end A246074

/-! ## A246074.P1758835830923625088

`∑[ceil(2^floor(n/6)/2)]`
-/

namespace A246074.P1758835830923625088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (⌊(n : ℚ) / 6⌋ : ℤ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246074.P1758835830923625088

namespace A246074

/-- `∑[ceil(2^floor(n/6)/2)]` -/
def P1758835830923625088.Spec : Prop :=
  ∀ n, P1758835830923625088.a n = A246074 (n + 1)

end A246074

/-! ## A246074.P8900973206195935288

`A166444(∑[A079979(n)])+a(n-1)` with `a(0)=1`
-/

namespace A246074.P8900973206195935288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079979 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A166444 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + a (n - 1)

end

end A246074.P8900973206195935288

namespace A246074

/-- `A166444(∑[A079979(n)])+a(n-1)` -/
def P8900973206195935288.Spec : Prop :=
  ∀ n, P8900973206195935288.a n = A246074 (n + 1)

end A246074

/-! ## A246074.P5425097104400422190

`∪[A005015(n), A103969(n+1)]`
-/

namespace A246074.P5425097104400422190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005015 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P5425097104400422190

namespace A246074

/-- `∪[A005015(n), A103969(n+1)]` -/
def P5425097104400422190.Spec : Prop :=
  ∀ n, (P5425097104400422190.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P10488294351321866628

`∩[A051038(n+1), A246075(n+1)]`
-/

namespace A246074.P10488294351321866628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P10488294351321866628

namespace A246074

/-- `∩[A051038(n+1), A246075(n+1)]` -/
def P10488294351321866628.Spec : Prop :=
  ∀ n, (P10488294351321866628.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P13728215394674412266

`∩[A084034(n+1), A246075(n+1)]`
-/

namespace A246074.P13728215394674412266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P13728215394674412266

namespace A246074

/-- `∩[A084034(n+1), A246075(n+1)]` -/
def P13728215394674412266.Spec : Prop :=
  ∀ n, (P13728215394674412266.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P4182166133907254405

`∩[A129304(n+1), A246075(n+1)]`
-/

namespace A246074.P4182166133907254405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P4182166133907254405

namespace A246074

/-- `∩[A129304(n+1), A246075(n+1)]` -/
def P4182166133907254405.Spec : Prop :=
  ∀ n, (P4182166133907254405.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P7336732343209499252

`∩[A033637(n+1), A246075(n+1)]`
-/

namespace A246074.P7336732343209499252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P7336732343209499252

namespace A246074

/-- `∩[A033637(n+1), A246075(n+1)]` -/
def P7336732343209499252.Spec : Prop :=
  ∀ n, (P7336732343209499252.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P5941001716354250320

`∩[A033620(n+1), A246075(n+1)]`
-/

namespace A246074.P5941001716354250320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P5941001716354250320

namespace A246074

/-- `∩[A033620(n+1), A246075(n+1)]` -/
def P5941001716354250320.Spec : Prop :=
  ∀ n, (P5941001716354250320.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P15219495957251079987

`∩[A246075(n+1), A376858(n+1)]`
-/

namespace A246074.P15219495957251079987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P15219495957251079987

namespace A246074

/-- `∩[A246075(n+1), A376858(n+1)]` -/
def P15219495957251079987.Spec : Prop :=
  ∀ n, (P15219495957251079987.a n : ℤ) = A246074 (n + 1)

end A246074

/-! ## A246074.P9309144887290854998

`∩[A246075(n+1), A302593(n+1)]`
-/

namespace A246074.P9309144887290854998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246074.P9309144887290854998

namespace A246074

/-- `∩[A246075(n+1), A302593(n+1)]` -/
def P9309144887290854998.Spec : Prop :=
  ∀ n, (P9309144887290854998.a n : ℤ) = A246074 (n + 1)

end A246074

/-!
# A246075: Paradigm shift sequence for a (-3,5) production scheme with replacement.

The programs for A246075, the canonical program `A246075.P10939652588601462763` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246075 has offset 1).

The definition of A246075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246075.P10939652588601462763

`ogf((1+2x+3x^2+4x^3+5x^4+6x^5+7x^6+6x^7+5x^8+4x^9+3x^10+2x^11+x^12)/(1-2x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246075

/-- `ogf((1+2x+3x^2+4x^3+5x^4+6x^5+7x^6+6x^7+5x^8+4x^9+3x^10+2x^11+x^12)/(1-2x^7))` -/
def P10939652588601462763.Spec : Prop :=
  ∀ n, P10939652588601462763.a n = A246075 (n + 1)

theorem P10939652588601462763.correct : P10939652588601462763.Spec := by
  intro n
  simp only [A246075, Nat.add_sub_cancel]

end A246075

/-! ## A246075.P1890903293994252911

`∑[ceil(2^(floor(n/7)-1))]`
-/

namespace A246075.P1890903293994252911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (⌊(n : ℚ) / 7⌋ - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246075.P1890903293994252911

namespace A246075

/-- `∑[ceil(2^(floor(n/7)-1))]` -/
def P1890903293994252911.Spec : Prop :=
  ∀ n, P1890903293994252911.a n = A246075 (n + 1)

end A246075

/-! ## A246075.P10814161791799772060

`∪[A152829(n+1), A246074(n+1)]`
-/

namespace A246075.P10814161791799772060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A246075.P10814161791799772060

namespace A246075

/-- `∪[A152829(n+1), A246074(n+1)]` -/
def P10814161791799772060.Spec : Prop :=
  ∀ n, (P10814161791799772060.a n : ℤ) = A246075 (n + 1)

end A246075

/-! ## A246075.P15058068396729828595

`∪[A005029(n), A246074(n+1)]`
-/

namespace A246075.P15058068396729828595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005029 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A246075.P15058068396729828595

namespace A246075

/-- `∪[A005029(n), A246074(n+1)]` -/
def P15058068396729828595.Spec : Prop :=
  ∀ n, (P15058068396729828595.a n : ℤ) = A246075 (n + 1)

end A246075

/-! ## A246075.P5305593620809127083

`∪[A160825(n+1), A246074(n+1)]`
-/

namespace A246075.P5305593620809127083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A246075.P5305593620809127083

namespace A246075

/-- `∪[A160825(n+1), A246074(n+1)]` -/
def P5305593620809127083.Spec : Prop :=
  ∀ n, (P5305593620809127083.a n : ℤ) = A246075 (n + 1)

end A246075

/-! ## A246075.P10231805954804573421

`∩[A115847(n), A321291(n+1)]`
-/

namespace A246075.P10231805954804573421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115847 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321291 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246075.P10231805954804573421

namespace A246075

/-- `∩[A115847(n), A321291(n+1)]` -/
def P10231805954804573421.Spec : Prop :=
  ∀ n, (P10231805954804573421.a n : ℤ) = A246075 (n + 1)

end A246075

/-! ## A246075.P3920806235829971120

`∩[A321291(n+1), A391852(n+1)]`
-/

namespace A246075.P3920806235829971120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391852 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246075.P3920806235829971120

namespace A246075

/-- `∩[A321291(n+1), A391852(n+1)]` -/
def P3920806235829971120.Spec : Prop :=
  ∀ n, (P3920806235829971120.a n : ℤ) = A246075 (n + 1)

end A246075

/-!
# A246076: Paradigm shift sequence for the (-2,5) production scheme with replacement.

The programs for A246076, there is no canonical definition to state claims against.
-/

/-! ## A246076.P10558093525035711063

`∑[∑[A341025(A055907(n))]]`
-/

namespace A246076.P10558093525035711063
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341025 ((A055907 n).toNat + 120)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246076.P10558093525035711063

/-! ## A246076.P2668642349203468806

`∑[∑[A316865(A281563(n+1)+1)]+1]`
-/

namespace A246076.P2668642349203468806
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316865 (A281563 (n + 1) + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246076.P2668642349203468806

/-! ## A246076.P15512113201849907282

`∑[A055642(A175899(A035441(n+1)))]`
-/

namespace A246076.P15512113201849907282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A175899 (A035441 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246076.P15512113201849907282

/-! ## A246076.P1081556203496046669

`∑[A178487(∑[A225816(n)])]`
-/

namespace A246076.P1081556203496046669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225816 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246076.P1081556203496046669

/-! ## A246076.P5704410954523143240

`∑[A055640(∏[A072170(n)])]`
-/

namespace A246076.P5704410954523143240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072170 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246076.P5704410954523143240

/-!
# A246077: Paradigm shift sequence for (-1,-3) production scheme with replacement.

The programs for A246077, the canonical program `A246077.P6837595992149669504` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246077 has offset 1).

The definition of A246077 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246077.P6837595992149669504

`ogf((1+2x+3x^2+4x^3+5x^4+4x^5+3x^6+2x^7+x^8+x^14)/(1-2x^5))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246077

/-- `ogf((1+2x+3x^2+4x^3+5x^4+4x^5+3x^6+2x^7+x^8+x^14)/(1-2x^5))` -/
def P6837595992149669504.Spec : Prop :=
  ∀ n, P6837595992149669504.a n = A246077 (n + 1)

theorem P6837595992149669504.correct : P6837595992149669504.Spec := by
  intro n
  simp only [A246077, Nat.add_sub_cancel]

end A246077

/-! ## A246077.P4593647147426860314

`record[A065362(A129129(n))]`
-/

namespace A246077.P4593647147426860314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065362 (A129129 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246077.P4593647147426860314

namespace A246077

/-- `record[A065362(A129129(n))]` -/
def P4593647147426860314.Spec : Prop :=
  ∀ n, P4593647147426860314.a n = A246077 (n + 1)

end A246077

/-! ## A246077.P2667442058360021850

`∑[A179051(∑[A327201(n)])]`
-/

namespace A246077.P2667442058360021850
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327201 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179051 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246077.P2667442058360021850

namespace A246077

/-- `∑[A179051(∑[A327201(n)])]` -/
def P2667442058360021850.Spec : Prop :=
  ∀ n, P2667442058360021850.a n = A246077 (n + 1)

end A246077

/-! ## A246077.P12254643918309875514

`∑[A055642(4*A147380(n+1))]`
-/

namespace A246077.P12254643918309875514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (4 * A147380 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246077.P12254643918309875514

namespace A246077

/-- `∑[A055642(4*A147380(n+1))]` -/
def P12254643918309875514.Spec : Prop :=
  ∀ n, P12254643918309875514.a n = A246077 (n + 1)

end A246077

/-! ## A246077.P17390943553187886141

`A360010(A358335(n+4)-A194441(n+4))`
-/

namespace A246077.P17390943553187886141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360010 (A358335 (n + 4) - A194441 (n + 4)).toNat

end

end A246077.P17390943553187886141

namespace A246077

/-- `A360010(A358335(n+4)-A194441(n+4))` -/
def P17390943553187886141.Spec : Prop :=
  ∀ n, P17390943553187886141.a n = A246077 (n + 1)

end A246077

/-!
# A246078: Paradigm shift sequence for (-1,4) production scheme with replacement.

The programs for A246078, there is no canonical definition to state claims against.
-/

/-! ## A246078.P9884739608808895657

`∑[A125891(A194837(A274384(n+1)))]`
-/

namespace A246078.P9884739608808895657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125891 (A194837 (A274384 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246078.P9884739608808895657

/-! ## A246078.P6683871693486752800

`∑[∑[A266502(A164845(n))]]`
-/

namespace A246078.P6683871693486752800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266502 (A164845 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246078.P6683871693486752800

/-! ## A246078.P16942965673373805382

`∑[A055642(A338213(n+2))]`
-/

namespace A246078.P16942965673373805382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A338213 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246078.P16942965673373805382

/-! ## A246078.P4320241643071718833

`∑[A055642(∏[A002637(n+1)])]`
-/

namespace A246078.P4320241643071718833
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002637 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246078.P4320241643071718833

/-! ## A246078.P10697237468346165161

`∑[∑[A316867(A318027(n+4))]]`
-/

namespace A246078.P10697237468346165161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316867 (A318027 (n + 4)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246078.P10697237468346165161

/-!
# A246079: Paradigm shift sequence for (-1,5) production scheme with replacement.

The programs for A246079, there is no canonical definition to state claims against.
-/

/-! ## A246079.P11873419011075195039

`∑[A055642(A128232(floor(n/3)))]`
-/

namespace A246079.P11873419011075195039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A128232 ⌊(n : ℚ) / 3⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246079.P11873419011075195039

/-! ## A246079.P16994392179856355731

`∑[A055642(A324166(floor(n/3)))]`
-/

namespace A246079.P16994392179856355731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A324166 ⌊(n : ℚ) / 3⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246079.P16994392179856355731

/-! ## A246079.P3616513193230627282

`∑[∑[A000035(A353692(n+3))]]`
-/

namespace A246079.P3616513193230627282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A353692 (n + 3)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246079.P3616513193230627282

/-! ## A246079.P83129321890900278

`∑[A055642(A002212(A029379(n)))]`
-/

namespace A246079.P83129321890900278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A002212 (A029379 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246079.P83129321890900278

/-! ## A246079.P1584368712566326244

`∑[A055642(A035661(A007294(n)))]`
-/

namespace A246079.P1584368712566326244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A035661 (A007294 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246079.P1584368712566326244

/-!
# A246080: Paradigm shift sequence for (0,2) production scheme with replacement.

The programs for A246080, the canonical program `A246080.P17938926747053045948` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246080 has offset 1).

The definition of A246080 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246080.P17938926747053045948

`3*a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=8, a(8)=10`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246080

/-- `3*a(n-6)` -/
def P17938926747053045948.Spec : Prop :=
  ∀ n, (P17938926747053045948.a n : ℤ) = A246080 (n + 1)

theorem P17938926747053045948.correct : P17938926747053045948.Spec := by
  intro n
  simp only [A246080, Nat.add_sub_cancel]

end A246080

/-! ## A246080.P7383389340096018048

`ogf((1+2x+3x^2+4x^3+5x^4+6x^5+4x^6+2x^7+x^8)/(1-3x^6))`
-/

namespace A246080.P7383389340096018048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 4, 5, 6, 4, 2, 1] [1, 0, 0, 0, 0, 0, -3] n

end

end A246080.P7383389340096018048

namespace A246080

/-- `ogf((1+2x+3x^2+4x^3+5x^4+6x^5+4x^6+2x^7+x^8)/(1-3x^6))` -/
def P7383389340096018048.Spec : Prop :=
  ∀ n, P7383389340096018048.a n = A246080 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7383389340096018048.correct : P7383389340096018048.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A246080, Nat.add_sub_cancel, A246080.P7383389340096018048.a, A246080.P17938926747053045948.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A246080

/-! ## A246080.P10016615021737714942

`∑[A182522(A131737(floor(n/2)))]`
-/

namespace A246080.P10016615021737714942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (A131737 ⌊(n : ℚ) / 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246080.P10016615021737714942

namespace A246080

/-- `∑[A182522(A131737(floor(n/2)))]` -/
def P10016615021737714942.Spec : Prop :=
  ∀ n, P10016615021737714942.a n = A246080 (n + 1)

end A246080

/-! ## A246080.P15774551006557056530

`A246082(2*(n+1))/2`
-/

namespace A246080.P15774551006557056530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246082 (2 * (n + 1)) : ℚ) / 2

end

end A246080.P15774551006557056530

namespace A246080

/-- `A246082(2*(n+1))/2` -/
def P15774551006557056530.Spec : Prop :=
  ∀ n, P15774551006557056530.a n = (A246080 (n + 1) : ℚ)

end A246080

/-! ## A246080.P9337174337574993939

`A246082(2*n+1)-a(n-1)` with `a(0)=1`
-/

namespace A246080.P9337174337574993939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A246082 (2 * n + 1) - a (n - 1)

end

end A246080.P9337174337574993939

namespace A246080

/-- `A246082(2*n+1)-a(n-1)` -/
def P9337174337574993939.Spec : Prop :=
  ∀ n, P9337174337574993939.a n = A246080 (n + 1)

end A246080

/-! ## A246080.P4552326592992321219

`record[A246082(n+1)/A141310(n)]`
-/

namespace A246080.P4552326592992321219
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246082 (n + 1) : ℚ) / (A141310 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246080.P4552326592992321219

namespace A246080

/-- `record[A246082(n+1)/A141310(n)]` -/
def P4552326592992321219.Spec : Prop :=
  ∀ n, P4552326592992321219.a n = (A246080 (n + 1) : ℚ)

end A246080

/-! ## A246080.P6149182057857122752

`record[A246082(n+1)/A020639(n+1)]`
-/

namespace A246080.P6149182057857122752
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246082 (n + 1) : ℚ) / (A020639 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246080.P6149182057857122752

namespace A246080

/-- `record[A246082(n+1)/A020639(n+1)]` -/
def P6149182057857122752.Spec : Prop :=
  ∀ n, P6149182057857122752.a n = (A246080 (n + 1) : ℚ)

end A246080

/-! ## A246080.P16766197507661134822

`record[A246082(n+1)/A074828(n+1)]`
-/

namespace A246080.P16766197507661134822
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246082 (n + 1) : ℚ) / (A074828 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246080.P16766197507661134822

namespace A246080

/-- `record[A246082(n+1)/A074828(n+1)]` -/
def P16766197507661134822.Spec : Prop :=
  ∀ n, P16766197507661134822.a n = (A246080 (n + 1) : ℚ)

end A246080

/-! ## A246080.P10610476827898670847

`∑[A246082(2*(n+1))-A246082(2*n+1)]`
-/

namespace A246080.P10610476827898670847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246082 (2 * (n + 1)) - A246082 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246080.P10610476827898670847

namespace A246080

/-- `∑[A246082(2*(n+1))-A246082(2*n+1)]` -/
def P10610476827898670847.Spec : Prop :=
  ∀ n, P10610476827898670847.a n = A246080 (n + 1)

end A246080

/-!
# A246081: Paradigm shift sequence for (0,3) production scheme with replacement.

The programs for A246081, the canonical program `A246081.P8234169930718859192` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246081 has offset 1).

The definition of A246081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A246081.P8234169930718859192

`ogf((1+2x+3x^2+4x^3+5x^4+6x^5+7x^6+8x^7+9x^8+7x^9+5x^10+3x^11+2x^12+x^13)/(1-3x^9))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A246081

/-- `ogf((1+2x+3x^2+4x^3+5x^4+6x^5+7x^6+8x^7+9x^8+7x^9+5x^10+3x^11+2x^12+x^13)/(1-3x^9))` -/
def P8234169930718859192.Spec : Prop :=
  ∀ n, P8234169930718859192.a n = A246081 (n + 1)

theorem P8234169930718859192.correct : P8234169930718859192.Spec := by
  intro n
  simp only [A246081, Nat.add_sub_cancel]

end A246081

/-! ## A246081.P9953062268493866683

`∑[A182522(A131737(floor(n/3)))]`
-/

namespace A246081.P9953062268493866683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (A131737 ⌊(n : ℚ) / 3⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246081.P9953062268493866683

namespace A246081

/-- `∑[A182522(A131737(floor(n/3)))]` -/
def P9953062268493866683.Spec : Prop :=
  ∀ n, P9953062268493866683.a n = A246081 (n + 1)

end A246081

/-! ## A246081.P15010635302755684874

`∑[A032742(A000792(floor(n/3)))]`
-/

namespace A246081.P15010635302755684874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A000792 ⌊(n : ℚ) / 3⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246081.P15010635302755684874

namespace A246081

/-- `∑[A032742(A000792(floor(n/3)))]` -/
def P15010635302755684874.Spec : Prop :=
  ∀ n, P15010635302755684874.a n = A246081 (n + 1)

end A246081

/-! ## A246081.P14009187736545937450

`∑[A109037(A000040(A062051(n)))]`
-/

namespace A246081.P14009187736545937450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109037 (A000040 (A062051 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246081.P14009187736545937450

namespace A246081

/-- `∑[A109037(A000040(A062051(n)))]` -/
def P14009187736545937450.Spec : Prop :=
  ∀ n, P14009187736545937450.a n = A246081 (n + 1)

end A246081

/-! ## A246081.P16159811950996922746

`∑[A161358(A005246(floor(n/3)))]`
-/

namespace A246081.P16159811950996922746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161358 (A005246 ⌊(n : ℚ) / 3⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246081.P16159811950996922746

namespace A246081

/-- `∑[A161358(A005246(floor(n/3)))]` -/
def P16159811950996922746.Spec : Prop :=
  ∀ n, P16159811950996922746.a n = A246081 (n + 1)

end A246081

/-!
# A246082: Paradigm shift sequence for (0,4) production scheme with replacement.

The programs for A246082, the canonical program `A246082.P3848407960839280997` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246082 has offset 1).

The definition of A246082 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2500 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246082.P3848407960839280997

`∑[A182522(A131737(floor(n/4)))]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A246082

/-- `∑[A182522(A131737(floor(n/4)))]` -/
def P3848407960839280997.Spec : Prop :=
  ∀ n, P3848407960839280997.a n = A246082 (n + 1)

theorem P3848407960839280997.correct : P3848407960839280997.Spec := by
  intro n
  simp only [A246082, Nat.add_sub_cancel]

end A246082

/-! ## A246082.P10446346644265914863

`∑[A032742(A000792(floor(n/4)))]`
-/

namespace A246082.P10446346644265914863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A000792 ⌊(n : ℚ) / 4⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246082.P10446346644265914863

namespace A246082

/-- `∑[A032742(A000792(floor(n/4)))]` -/
def P10446346644265914863.Spec : Prop :=
  ∀ n, P10446346644265914863.a n = A246082 (n + 1)

end A246082

/-! ## A246082.P16449853594642606833

`∑[A000120(A211768(A054893(n)))]`
-/

namespace A246082.P16449853594642606833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A211768 (A054893 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246082.P16449853594642606833

namespace A246082

/-- `∑[A000120(A211768(A054893(n)))]` -/
def P16449853594642606833.Spec : Prop :=
  ∀ n, P16449853594642606833.a n = A246082 (n + 1)

end A246082

/-! ## A246082.P9410309589923659456

`∑[A227350(A131666(A008619(n)))]`
-/

namespace A246082.P9410309589923659456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227350 (A131666 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246082.P9410309589923659456

namespace A246082

/-- `∑[A227350(A131666(A008619(n)))]` -/
def P9410309589923659456.Spec : Prop :=
  ∀ n, P9410309589923659456.a n = A246082 (n + 1)

end A246082

/-! ## A246082.P17160156293615216018

`∑[A227350(A132780(A092533(n)))]`
-/

namespace A246082.P17160156293615216018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227350 (A132780 (A092533 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246082.P17160156293615216018

namespace A246082

/-- `∑[A227350(A132780(A092533(n)))]` -/
def P17160156293615216018.Spec : Prop :=
  ∀ n, P17160156293615216018.a n = A246082 (n + 1)

end A246082

/-!
# A246083: Paradigm shift sequence for (0,5) production scheme with replacement.

The programs for A246083, the canonical program `A246083.P14460450737891075093` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A246083 has offset 1).

The definition of A246083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A246083.P14460450737891075093

`∑[A182522(A131737(floor(n/5)))]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A246083

/-- `∑[A182522(A131737(floor(n/5)))]` -/
def P14460450737891075093.Spec : Prop :=
  ∀ n, P14460450737891075093.a n = A246083 (n + 1)

theorem P14460450737891075093.correct : P14460450737891075093.Spec := by
  intro n
  simp only [A246083, Nat.add_sub_cancel]

end A246083

/-! ## A246083.P17468506094427393916

`∑[A032742(A000792(floor(n/5)))]`
-/

namespace A246083.P17468506094427393916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A000792 ⌊(n : ℚ) / 5⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246083.P17468506094427393916

namespace A246083

/-- `∑[A032742(A000792(floor(n/5)))]` -/
def P17468506094427393916.Spec : Prop :=
  ∀ n, P17468506094427393916.a n = A246083 (n + 1)

end A246083

/-! ## A246083.P2545496726190223378

`∑[A000120(A001349(floor(n/5)))]`
-/

namespace A246083.P2545496726190223378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A001349 ⌊(n : ℚ) / 5⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246083.P2545496726190223378

namespace A246083

/-- `∑[A000120(A001349(floor(n/5)))]` -/
def P2545496726190223378.Spec : Prop :=
  ∀ n, P2545496726190223378.a n = A246083 (n + 1)

end A246083

/-! ## A246083.P16551864005845920853

`∑[A112348(A108105(n))]`
-/

namespace A246083.P16551864005845920853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112348 (A108105 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246083.P16551864005845920853

namespace A246083

/-- `∑[A112348(A108105(n))]` -/
def P16551864005845920853.Spec : Prop :=
  ∀ n, P16551864005845920853.a n = A246083 (n + 1)

end A246083

/-! ## A246083.P13582746340239269122

`∑[A043537(A027868(n)!)]`
-/

namespace A246083.P13582746340239269122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043537 (Nat.factorial (A027868 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246083.P13582746340239269122

namespace A246083

/-- `∑[A043537(A027868(n)!)]` -/
def P13582746340239269122.Spec : Prop :=
  ∀ n, P13582746340239269122.a n = A246083 (n + 1)

end A246083

/-!
# A246084: Paradigm shift sequence for (1,2) production scheme with replacement.

The programs for A246084, there is no canonical definition to state claims against.
-/

/-! ## A246084.P12908890306302500705

`A246090(2*(n+1))/2`
-/

namespace A246084.P12908890306302500705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246090 (2 * (n + 1)) : ℚ) / 2

end

end A246084.P12908890306302500705

/-! ## A246084.P8502642946758370389

`record[A246090(n+1)/A141056(n)]`
-/

namespace A246084.P8502642946758370389
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246090 (n + 1) : ℚ) / (A141056 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246084.P8502642946758370389

/-! ## A246084.P11858830415373300980

`record[A246090(n+1)/A141310(n)]`
-/

namespace A246084.P11858830415373300980
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246090 (n + 1) : ℚ) / (A141310 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246084.P11858830415373300980

/-! ## A246084.P10257946387891340960

`record[A246090(n+1)/A020639(n+1)]`
-/

namespace A246084.P10257946387891340960
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246090 (n + 1) : ℚ) / (A020639 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246084.P10257946387891340960

/-! ## A246084.P8668696554475455183

`A014682(A246090(2*(n+1)))`
-/

namespace A246084.P8668696554475455183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A246090 (2 * (n + 1))).toNat

end

end A246084.P8668696554475455183

/-!
# A246085: Paradigm shift sequence for (1,3) production scheme with replacement.

The programs for A246085, there is no canonical definition to state claims against.
-/

/-! ## A246085.P16821259366226734558

`∑[∑[A340998(A003071(n+1))]]`
-/

namespace A246085.P16821259366226734558
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340998 ((A003071 (n + 1)).toNat + 140)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246085.P16821259366226734558

/-! ## A246085.P2946298033925787581

`∑[∑[A358841(A029968(n+1))]]`
-/

namespace A246085.P2946298033925787581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358841 (A029968 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246085.P2946298033925787581

/-! ## A246085.P6795343121615390188

`∑[A055642(∏[A174726(n+2)])]`
-/

namespace A246085.P6795343121615390188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246085.P6795343121615390188

/-! ## A246085.P13147066557751406798

`lt[A191314(3*n), A190414(n+1)]`
-/

namespace A246085.P13147066557751406798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191314 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190414 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246085.P13147066557751406798

/-! ## A246085.P6004200297399532081

`∑[A055642(A331884(A005206(n)))]`
-/

namespace A246085.P6004200297399532081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A331884 (A005206 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246085.P6004200297399532081

/-!
# A246086: Paradigm shift sequence for (1,4) production scheme with replacement.

The programs for A246086, there is no canonical definition to state claims against.
-/

/-! ## A246086.P9254300083862784307

`∑[n+2-∑[A168181(A147955(n))]]`
-/

namespace A246086.P9254300083862784307
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168181 (A147955 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246086.P9254300083862784307

/-! ## A246086.P15449941926111171040

`∑[∑[A010051(A231901((n+1)²)-n+1)]]`
-/

namespace A246086.P15449941926111171040
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A231901 ((n + 1) ^ 2) - (n : ℤ) + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246086.P15449941926111171040

/-! ## A246086.P18089515879428014615

`∑[∑[A058342(A215204(n+2))]+1]`
-/

namespace A246086.P18089515879428014615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058342 (A215204 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246086.P18089515879428014615

/-! ## A246086.P3084643264215686267

`∑[∑[A363807(A260828(n+1))]]`
-/

namespace A246086.P3084643264215686267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363807 (A260828 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246086.P3084643264215686267

/-!
# A246087: Paradigm shift sequence for (1,5) production scheme with replacement.

The programs for A246087, there is no canonical definition to state claims against.
-/

/-! ## A246087.P13853688755805009129

`∑[A043537(A025833(n)!)]`
-/

namespace A246087.P13853688755805009129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043537 (Nat.factorial (A025833 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246087.P13853688755805009129

/-! ## A246087.P69898817422098111

`∑[A262190(A025833(n)!)]`
-/

namespace A246087.P69898817422098111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262190 (Nat.factorial (A025833 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246087.P69898817422098111

/-! ## A246087.P7210931607371589932

`filter[A246091(n+1), A242718(#)]`
-/

namespace A246087.P7210931607371589932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A242718 (f1 j).toNat = 1) n)

end

end A246087.P7210931607371589932

/-! ## A246087.P4518691559068498837

`∑[∑[A266326(A260501(n+1))]]`
-/

namespace A246087.P4518691559068498837
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266326 (A260501 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246087.P4518691559068498837

/-! ## A246087.P1632238468239709478

`∑[∑[A342025(A186482(n+1))]]`
-/

namespace A246087.P1632238468239709478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342025 (A186482 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246087.P1632238468239709478

/-!
# A246088: Paradigm shift sequence for (2,2) production scheme with replacement.

The programs for A246088, there is no canonical definition to state claims against.
-/

/-! ## A246088.P365963666919901427

`A246098(2*(1+n))/2`
-/

namespace A246088.P365963666919901427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246098 (2 * (1 + n)) : ℚ) / 2

end

end A246088.P365963666919901427

/-! ## A246088.P16785494215507147070

`ceil(A246098(A103517(n))/2)`
-/

namespace A246088.P16785494215507147070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A246098 (A103517 n).toNat : ℚ) / 2⌉

end

end A246088.P16785494215507147070

/-! ## A246088.P15157531709360413922

`record[A246098(n+1)/A061393(n)]`
-/

namespace A246088.P15157531709360413922
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246098 (n + 1) : ℚ) / (A061393 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246088.P15157531709360413922

/-! ## A246088.P10748654487217174481

`record[A246098(n+1)/A141310(n)]`
-/

namespace A246088.P10748654487217174481
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246098 (n + 1) : ℚ) / (A141310 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A246088.P10748654487217174481

/-! ## A246088.P16632670684491152484

`(A246098(A103517(n))+A000007(n))/2`
-/

namespace A246088.P16632670684491152484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246098 (A103517 n).toNat + A000007 n : ℚ) / 2

end

end A246088.P16632670684491152484

/-! ## A246088.P14301081414670288579

`(A246098(A103517(n))/2)^A001222(A006005(n+1))`
-/

namespace A246088.P14301081414670288579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A246098 (A103517 n).toNat : ℚ) / 2) ^ (A001222 (A006005 (n + 1)).toNat : ℤ)

end

end A246088.P14301081414670288579

/-! ## A246088.P12384135090009401078

`A000038(a(n-1))+A246098(A103517(n))/2` with `a(0)=1`
-/

namespace A246088.P12384135090009401078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A000038 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℚ) + (A246098 (A103517 n).toNat : ℚ) / 2

end

end A246088.P12384135090009401078

/-! ## A246088.P5713948101896601874

`A004525(A246098(2*(n+1)))`
-/

namespace A246088.P5713948101896601874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A246098 (2 * (n + 1))).toNat

end

end A246088.P5713948101896601874

/-!
# A246089: Paradigm shift sequence for (2,3) production scheme with replacement.

The programs for A246089, there is no canonical definition to state claims against.
-/

/-! ## A246089.P14020633180827307503

`∑[∑[A100910(A162234(n+1))]]`
-/

namespace A246089.P14020633180827307503
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100910 (A162234 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246089.P14020633180827307503

/-! ## A246089.P4645818871756107642

`∑[∑[A055641(A154921(n+1))]+1]`
-/

namespace A246089.P4645818871756107642
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A154921 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246089.P4645818871756107642

/-! ## A246089.P14933728052414674663

`∑[∑[A023531(A342716(2*n+1))]+1]`
-/

namespace A246089.P14933728052414674663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (A342716 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246089.P14933728052414674663

/-! ## A246089.P6670725483988691303

`∑[∑[A055641(A073336(n))]]`
-/

namespace A246089.P6670725483988691303
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A073336 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246089.P6670725483988691303

/-! ## A246089.P10030108534325296127

`∑[∑[A369975(A027660(n))]]`
-/

namespace A246089.P10030108534325296127
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369975 (A027660 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246089.P10030108534325296127

/-!
# A246090: Paradigm shift sequence for (2,4) production scheme with replacement.

The programs for A246090, there is no canonical definition to state claims against.
-/

/-! ## A246090.P16039420428358411674

`∑[A055642(A029731(A008619(n)))]`
-/

namespace A246090.P16039420428358411674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A029731 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246090.P16039420428358411674

/-! ## A246090.P12917989741254512696

`∑[A055642(6^A131981(n+1))]`
-/

namespace A246090.P12917989741254512696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A131981 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246090.P12917989741254512696

/-! ## A246090.P8438163517248963421

`∑[A055642(A011782(A029135(n)))]`
-/

namespace A246090.P8438163517248963421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A011782 (A029135 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246090.P8438163517248963421

/-! ## A246090.P2559366826311778955

`∑[A055642(A042289(A025793(n)))]`
-/

namespace A246090.P2559366826311778955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A042289 (A025793 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246090.P2559366826311778955

/-! ## A246090.P7635913708625892356

`∪[A246086(n+1), A345011(A362608(3*(n+1)))]`
-/

namespace A246090.P7635913708625892356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345011 (A362608 (3 * (n + 1))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A246090.P7635913708625892356

/-!
# A246091: Paradigm shift sequence for (2,5) production scheme with replacement.

The programs for A246091, there is no canonical definition to state claims against.
-/

/-! ## A246091.P4101288985965333008

`∑[∑[A025469(A189666(n+2)²)]]`
-/

namespace A246091.P4101288985965333008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025469 (A189666 (n + 2) ^ 2).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246091.P4101288985965333008

/-! ## A246091.P7305301315181622737

`∑[∑[A006996(A060662(n+5))]]`
-/

namespace A246091.P7305301315181622737
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006996 (A060662 (n + 5)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246091.P7305301315181622737

/-! ## A246091.P444545944830274288

`∑[∑[A005136(A010893(n))]]`
-/

namespace A246091.P444545944830274288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A010893 (n + 13)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246091.P444545944830274288

/-! ## A246091.P12630155364443958815

`∑[A058318(∑[A010893(n)])]`
-/

namespace A246091.P12630155364443958815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010893 (n + 13)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058318 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246091.P12630155364443958815

/-! ## A246091.P14409119151790386747

`∑[A092542(∑[A010893(n)])]`
-/

namespace A246091.P14409119151790386747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010893 (n + 13)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092542 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246091.P14409119151790386747

/-!
# A246092: Paradigm shift sequence for (3,2) production scheme with replacement.

The programs for A246092, there is no canonical definition to state claims against.
-/

/-! ## A246092.P15186076915766721318

`lt[A004526(A207645(2*n+1)), n]`
-/

namespace A246092.P15186076915766721318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A207645 (2 * n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A246092.P15186076915766721318

/-! ## A246092.P15855511929389676827

`∑[∑[A099104(A179874(2*n+3)+1)]]`
-/

namespace A246092.P15855511929389676827
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099104 (A179874 (2 * n + 3) + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246092.P15855511929389676827

/-! ## A246092.P782672357392267964

`lt[A118933(n), A308334(A056105(n))]`
-/

namespace A246092.P782672357392267964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118933 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308334 (A056105 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246092.P782672357392267964

/-! ## A246092.P1464315009249975261

`lt[A118933(n), A026430(A064987(n+1))]`
-/

namespace A246092.P1464315009249975261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118933 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026430 (A064987 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246092.P1464315009249975261

/-! ## A246092.P17401139060283167050

`lt[A059023(n+4), A139251(A108787(n+1))]`
-/

namespace A246092.P17401139060283167050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059023 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139251 (A108787 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246092.P17401139060283167050

/-!
# A246093: Paradigm shift sequence for (3,3) production scheme with replacement.

The programs for A246093, there is no canonical definition to state claims against.
-/

/-! ## A246093.P8356944523564138301

`∑[A094528(floor(n/6)!)]`
-/

namespace A246093.P8356944523564138301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094528 (Nat.factorial ⌊(n : ℚ) / 6⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246093.P8356944523564138301

/-! ## A246093.P8413356901359574582

`∑[A101787(floor(n/6)!)]`
-/

namespace A246093.P8413356901359574582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101787 (Nat.factorial ⌊(n : ℚ) / 6⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246093.P8413356901359574582

/-! ## A246093.P4629703352979772841

`∑[A106486(floor(n/6)!)]`
-/

namespace A246093.P4629703352979772841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106486 (Nat.factorial ⌊(n : ℚ) / 6⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246093.P4629703352979772841

/-! ## A246093.P16964442281963845713

`∑[A102746(A152467(n)!)]`
-/

namespace A246093.P16964442281963845713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102746 (Nat.factorial (A152467 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246093.P16964442281963845713

/-! ## A246093.P18308640967100231577

`∑[A339399(A152467(n)!)]`
-/

namespace A246093.P18308640967100231577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339399 (Nat.factorial (A152467 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246093.P18308640967100231577

/-!
# A246094: Paradigm shift sequence for (3,4) production scheme with replacement.

The programs for A246094, there is no canonical definition to state claims against.
-/

/-! ## A246094.P12427829618899359950

`∑[∑[A361024(A160775(n+4))]]`
-/

namespace A246094.P12427829618899359950
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361024 (A160775 (n + 4)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246094.P12427829618899359950

/-! ## A246094.P5305391739582695520

`lt[n+1-a(n-1)%a(a(n-1)%n), 24]` with `a(0)=50, a(1)=3`
-/

namespace A246094.P5305391739582695520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [50, 3] fun n f1 =>
  (n + 1 : ℤ) - Int.tmod (f1 (n - 1)) (f1 (Int.tmod (f1 (n - 1)) (n : ℤ)).toNat)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A246094.P5305391739582695520

/-! ## A246094.P2663684283263075570

`lt[sqrt(A053264(n)), dr(3*n²)]`
-/

namespace A246094.P2663684283263075570
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053264 n : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (3 * n ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A246094.P2663684283263075570

/-! ## A246094.P15456575302526970927

`lt[A147666(n), log2(A017765(n))]`
-/

namespace A246094.P15456575302526970927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147666 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A017765 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A246094.P15456575302526970927

/-! ## A246094.P14865119792932199908

`lt[A080030(n²), A211422(3*n)]`
-/

namespace A246094.P14865119792932199908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080030 (n ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211422 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246094.P14865119792932199908

/-!
# A246095: Paradigm shift sequence for (3,5) production scheme with replacement.

The programs for A246095, there is no canonical definition to state claims against.
-/

/-! ## A246095.P4124820406053690505

`∩[A356944(n+1)-2, A246103(A356944(n+1))]`
-/

namespace A246095.P4124820406053690505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246103 (A356944 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246095.P4124820406053690505

/-! ## A246095.P15513206990695294562

`∑[∑[A249832(A241086(n)²)]]`
-/

namespace A246095.P15513206990695294562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 (A241086 n ^ 2).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246095.P15513206990695294562

/-! ## A246095.P10451351846179815281

`∑[∑[A098108(A065610(n))]]`
-/

namespace A246095.P10451351846179815281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098108 (A065610 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246095.P10451351846179815281

/-! ## A246095.P3846055654937224354

`∑[∑[A091225(A023272(n+1))]]`
-/

namespace A246095.P3846055654937224354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (A023272 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246095.P3846055654937224354

/-! ## A246095.P5798583052624966856

`∑[∑[A258021(A346125(n+1))]]`
-/

namespace A246095.P5798583052624966856
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258021 (A346125 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246095.P5798583052624966856

/-!
# A246096: Paradigm shift sequence for (4,2) production scheme with replacement.

The programs for A246096, there is no canonical definition to state claims against.
-/

/-! ## A246096.P3210712677820340669

`lt[A199237(A064578(n+1)), n]`
-/

namespace A246096.P3210712677820340669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199237 (A064578 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A246096.P3210712677820340669

/-! ## A246096.P10348220671629764304

`lt[A026810(A318772(n)), A278489(n)]`
-/

namespace A246096.P10348220671629764304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (A318772 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278489 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246096.P10348220671629764304

/-! ## A246096.P357854110077687078

`lt[A318743(A318772(n)), A187289(n+1)]`
-/

namespace A246096.P357854110077687078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318743 (A318772 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187289 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246096.P357854110077687078

/-! ## A246096.P5890366702392109537

`lt[A000127(A318772(n)), A100449(3*n)]`
-/

namespace A246096.P5890366702392109537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000127 (A318772 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100449 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246096.P5890366702392109537

/-! ## A246096.P17640456725627352740

`lt[A226903(A318772(n)), A003215(3*n)]`
-/

namespace A246096.P17640456725627352740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226903 (A318772 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246096.P17640456725627352740

/-!
# A246097: Paradigm shift sequence for (4,3) production scheme with replacement.

The programs for A246097, there is no canonical definition to state claims against.
-/

/-! ## A246097.P84011969082425804

`∑[A156077(∑[A125005(3*n+5)]+1)]`
-/

namespace A246097.P84011969082425804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125005 (3 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246097.P84011969082425804

/-! ## A246097.P15101829973441775711

`lt[A059025(n+6), A164955(A352272(n+1))]`
-/

namespace A246097.P15101829973441775711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059025 (n + 6)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164955 (A352272 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A246097.P15101829973441775711

/-! ## A246097.P13424843819635240689

`∑[A043562(A187069(A008497(n)))]`
-/

namespace A246097.P13424843819635240689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A187069 (A008497 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246097.P13424843819635240689

/-! ## A246097.P16481863023060151978

`∑[∑[A286939(A321069(n+1))]]`
-/

namespace A246097.P16481863023060151978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286939 (A321069 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246097.P16481863023060151978

/-! ## A246097.P11840834558171506355

`∑[A178334(A028242(A271783(2*n+3)))]`
-/

namespace A246097.P11840834558171506355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 (A028242 (A271783 (2 * n + 3)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246097.P11840834558171506355

/-!
# A246098: Paradigm shift sequence for (4,4) production scheme with replacement.

The programs for A246098, there is no canonical definition to state claims against.
-/

/-! ## A246098.P13536335811820276337

`∑[A101787(floor(n/8)!)]`
-/

namespace A246098.P13536335811820276337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101787 (Nat.factorial ⌊(n : ℚ) / 8⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246098.P13536335811820276337

/-! ## A246098.P10975022375130891377

`∑[A106486(floor(n/8)!)]`
-/

namespace A246098.P10975022375130891377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106486 (Nat.factorial ⌊(n : ℚ) / 8⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246098.P10975022375130891377

/-! ## A246098.P1642397045040175388

`∑[A140735(floor(n/8)!)]`
-/

namespace A246098.P1642397045040175388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140735 (Nat.factorial ⌊(n : ℚ) / 8⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246098.P1642397045040175388

/-! ## A246098.P9453890831710730531

`∑[A339399(floor(n/8)!)]`
-/

namespace A246098.P9453890831710730531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339399 (Nat.factorial ⌊(n : ℚ) / 8⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246098.P9453890831710730531

/-! ## A246098.P10051218821046126396

`∑[A339491(floor(n/8)!)]`
-/

namespace A246098.P10051218821046126396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339491 (Nat.factorial ⌊(n : ℚ) / 8⌋.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246098.P10051218821046126396

/-!
# A246099: Paradigm shift sequence for (4,5) production scheme with replacement.

The programs for A246099, there is no canonical definition to state claims against.
-/

/-! ## A246099.P9403780824757452578

`∑[∑[A082784(A039906(n+1))]]`
-/

namespace A246099.P9403780824757452578
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082784 (A039906 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246099.P9403780824757452578

/-! ## A246099.P1453890202606760621

`∑[A318874(∏[A146292(n+1)])]`
-/

namespace A246099.P1453890202606760621
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146292 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318874 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246099.P1453890202606760621

/-! ## A246099.P17432364776386648526

`∑[A001227(∏[A146292(n+1)])]`
-/

namespace A246099.P17432364776386648526
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146292 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246099.P17432364776386648526

/-! ## A246099.P17604263160055577484

`∑[A050320(∏[A146292(n+1)])]`
-/

namespace A246099.P17604263160055577484
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146292 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050320 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A246099.P17604263160055577484

/-! ## A246099.P6865601596627856168

`∩[A246103(n+1), A356944(n+1)]`
-/

namespace A246099.P6865601596627856168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A246099.P6865601596627856168

