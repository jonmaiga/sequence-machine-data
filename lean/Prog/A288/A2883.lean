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
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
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
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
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
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A288300: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 438", based on the 5-celled von Neumann neighborhood.

The programs for A288300, there is no canonical definition to state claims against.
-/

/-! ## A288300.P11122032304455778289

`A000042(n+1)%A289527(A028310(n))`
-/

namespace A288300.P11122032304455778289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A289527 (A028310 n).toNat)

end

end A288300.P11122032304455778289

/-! ## A288300.P3124494796192700656

`A288903(n)+A288503(n)-A289527(n)`
-/

namespace A288300.P3124494796192700656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288903 n + A288503 n - A289527 n

end

end A288300.P3124494796192700656

/-! ## A288300.P8530769510158790740

`A007088(A288302(n))`
-/

namespace A288300.P8530769510158790740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288302 n).toNat

end

end A288300.P8530769510158790740

/-!
# A288301: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 438", based on the 5-celled von Neumann neighborhood.

The programs for A288301, there is no canonical definition to state claims against.
-/

/-! ## A288301.P15806908189217894965

`A289376(n)+A288436(n)-A289528(n)`
-/

namespace A288301.P15806908189217894965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289376 n + A288436 n - A289528 n

end

end A288301.P15806908189217894965

/-! ## A288301.P5458885493325577783

`A289527(n)+A288300(n)-A289528(n)`
-/

namespace A288301.P5458885493325577783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A289528 n

end

end A288301.P5458885493325577783

/-! ## A288301.P3543601434152398610

`A000042(n+1)-A289528(n)%A289150(n)`
-/

namespace A288301.P3543601434152398610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A289528 n) (A289150 n)

end

end A288301.P3543601434152398610

/-! ## A288301.P12933962921120640220

`A154272(n+3)+A000042(n+1)-A289528(n)`
-/

namespace A288301.P12933962921120640220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 3) + A000042 (n + 1) - A289528 n

end

end A288301.P12933962921120640220

/-! ## A288301.P3772980248093279771

`A286508(n)*A305989(A288302(n))`
-/

namespace A288301.P3772980248093279771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286508 n * A305989 (A288302 n).toNat

end

end A288301.P3772980248093279771

/-!
# A288302: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 438", based on the 5-celled von Neumann neighborhood.

The programs for A288302, there is no canonical definition to state claims against.
-/

/-! ## A288302.P13289795282061821408

`A095121(n)+1-A289529(n)`
-/

namespace A288302.P13289795282061821408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + 1 - A289529 n

end

end A288302.P13289795282061821408

/-! ## A288302.P16789047219024917539

`A126646(n)%A289529(A028310(n))`
-/

namespace A288302.P16789047219024917539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126646 n) (A289529 (A028310 n).toNat)

end

end A288302.P16789047219024917539

/-! ## A288302.P1379596676018043270

`A000007(n)+A126646(n)-A289529(n)`
-/

namespace A288302.P1379596676018043270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A126646 n - A289529 n)

end

end A288302.P1379596676018043270

/-! ## A288302.P4468687837087758237

`A288897(n)+A288338(n)-A289529(n)`
-/

namespace A288302.P4468687837087758237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288897 n + A288338 n - A289529 n

end

end A288302.P4468687837087758237

/-! ## A288302.P6156159861996723449

`A288303(n)+A289530(n)-A289529(n)`
-/

namespace A288302.P6156159861996723449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288303 n + (A289530 n - A289529 n)

end

end A288302.P6156159861996723449

/-! ## A288302.P8542169839119625816

`or(A000051(n), A000225(n))-A289529(n)`
-/

namespace A288302.P8542169839119625816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000051 n) (A000225 n) - A289529 n

end

end A288302.P8542169839119625816

/-! ## A288302.P9941535795694521249

`A127330(A000124(n))-A289529(n)`
-/

namespace A288302.P9941535795694521249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A289529 n

end

end A288302.P9941535795694521249

/-!
# A288303: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 438", based on the 5-celled von Neumann neighborhood.

The programs for A288303, there is no canonical definition to state claims against.
-/

/-! ## A288303.P11040907494198137738

`A288302(n)+A289529(n)-A289530(n)`
-/

namespace A288303.P11040907494198137738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288302 n + (A289529 n - A289530 n)

end

end A288303.P11040907494198137738

/-! ## A288303.P6676984222330852592

`A126646(n)-A289530(n)%A126646(n)`
-/

namespace A288303.P6676984222330852592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289530 n) (A126646 n)

end

end A288303.P6676984222330852592

/-! ## A288303.P14777816606065056643

`or(A000051(n), A000225(n))-A289530(n)`
-/

namespace A288303.P14777816606065056643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000051 n) (A000225 n) - A289530 n

end

end A288303.P14777816606065056643

/-! ## A288303.P2351639080540993736

`A127330(A000124(n))-A289530(n)`
-/

namespace A288303.P2351639080540993736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A289530 n

end

end A288303.P2351639080540993736

/-! ## A288303.P3805707613501920271

`xor(A126646(n)%A289527(n), A289530(n))`
-/

namespace A288303.P3805707613501920271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A289527 n)) (A289530 n)

end

end A288303.P3805707613501920271

/-!
# A288304: Primes of the form k!6+9, where k!6 is the sextuple factorial number (A085158).

The programs for A288304, there is no canonical definition to state claims against.
-/

/-! ## A288304.P4443656158813402160

`A085158(A288154(n+1))+9`
-/

namespace A288304.P4443656158813402160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A288154 (n + 1)).toNat + 9

end

end A288304.P4443656158813402160

/-!
# A288306: Fixed point of the mapping 00->0010, 1->110, starting with 00.

The programs for A288306, there is no canonical definition to state claims against.
-/

/-! ## A288306.P18362293922685316747

`Δ[fp[A288308(n+1)]]`
-/

namespace A288306.P18362293922685316747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288308 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288306.P18362293922685316747

/-! ## A288306.P7026157393242865500

`char[A288308(1+n)-1]`
-/

namespace A288306.P7026157393242865500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288308 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288306.P7026157393242865500

/-! ## A288306.P12118676180620518394

`char[comp[A288307(1+n)-1]]`
-/

namespace A288306.P12118676180620518394
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288307 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288306.P12118676180620518394

/-! ## A288306.P15582743524403382350

`1-char[A288307(n+1)-1]`
-/

namespace A288306.P15582743524403382350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288307 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288306.P15582743524403382350

/-! ## A288306.P14616801115314154585

`char[A023443(comp[A288307(n+1)])]`
-/

namespace A288306.P14616801115314154585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288307 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288306.P14616801115314154585

/-!
# A288307: Positions of 0 in A288306; complement of A288308.

The programs for A288307, there is no canonical definition to state claims against.
-/

/-! ## A288307.P3973884581341944585

`comp[A288308(1+n)-1]+1`
-/

namespace A288307.P3973884581341944585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288308 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288307.P3973884581341944585

/-! ## A288307.P7975018770960888590

`eq[0, A288306(1+n)]+1`
-/

namespace A288307.P7975018770960888590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288307.P7975018770960888590

/-! ## A288307.P12040565094753865112

`record[1-n*A288306(n+1)+n]`
-/

namespace A288307.P12040565094753865112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ) * A288306 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288307.P12040565094753865112

/-! ## A288307.P14425267733633039523

`eq[A000007(n), A288306(A028310(n))]`
-/

namespace A288307.P14425267733633039523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288307.P14425267733633039523

/-! ## A288307.P1920641912876617450

`comp[n*A288306(abs(1-n)+1)]`
-/

namespace A288307.P1920641912876617450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288306 (|1 - (n : ℤ)| + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288307.P1920641912876617450

/-! ## A288307.P13921679072181611359

`record[A025480(A288306(n+1)+2*(n+1))]`
-/

namespace A288307.P13921679072181611359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A288306 (n + 1) + (2 * (n + 1) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288307.P13921679072181611359

/-! ## A288307.P97090737636729893

`record[A131732(A288306(n+1)+A005843(n))]`
-/

namespace A288307.P97090737636729893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 (A288306 (n + 1) + A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288307.P97090737636729893

/-! ## A288307.P2462762707421116675

`record[A028242(A005843(n)-A288306(n+1))]`
-/

namespace A288307.P2462762707421116675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A005843 n - A288306 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288307.P2462762707421116675

/-! ## A288307.P13437201186813102830

`record[A004736(A000124(n)-A288306(n+1))]`
-/

namespace A288307.P13437201186813102830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A000124 n - A288306 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288307.P13437201186813102830

/-!
# A288308: Positions of 1 in A288306; complement of A288307.

The programs for A288308, there is no canonical definition to state claims against.
-/

/-! ## A288308.P4649658547960635734

`comp[A288307(1+n)-1]+1`
-/

namespace A288308.P4649658547960635734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288307 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288308.P4649658547960635734

/-! ## A288308.P298037469456782268

`eq[1, A288306(1+n)]+1`
-/

namespace A288308.P298037469456782268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288308.P298037469456782268

/-! ## A288308.P1746699548784560222

`eq[1, A288306(A028310(n))]`
-/

namespace A288308.P1746699548784560222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288308.P1746699548784560222

/-! ## A288308.P7757741487490361784

`filter[A344180(n), A288306(#)]`
-/

namespace A288308.P7757741487490361784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P7757741487490361784

/-! ## A288308.P124437767443613419

`eq[1, A288306(A000007(n)+n)]`
-/

namespace A288308.P124437767443613419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288308.P124437767443613419

/-! ## A288308.P2833167302221465883

`filter[A092942(n+1), A288306(#)]`
-/

namespace A288308.P2833167302221465883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P2833167302221465883

/-! ## A288308.P1973250313807938705

`filter[A133622(n+1), A288306(#)]`
-/

namespace A288308.P1973250313807938705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P1973250313807938705

/-! ## A288308.P12962585165635653587

`filter[A152271(n), A288306(#)]`
-/

namespace A288308.P12962585165635653587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P12962585165635653587

/-! ## A288308.P8036412297104120564

`filter[A158416(n), A288306(#)]`
-/

namespace A288308.P8036412297104120564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P8036412297104120564

/-! ## A288308.P10247141938401489889

`filter[A038459(n+1), A288306(#)]`
-/

namespace A288308.P10247141938401489889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P10247141938401489889

/-! ## A288308.P9746140468485024755

`eq[1, A288306(A065033(2*n))]`
-/

namespace A288308.P9746140468485024755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288308.P9746140468485024755

/-! ## A288308.P9805816120439329027

`filter[A100727(n), A288306(#)]`
-/

namespace A288308.P9805816120439329027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288306 (f1 j).toNat = 1) n)

end

end A288308.P9805816120439329027

/-! ## A288308.P303118034853024886

`eq[1, A288306(A233583(n+1))]`
-/

namespace A288308.P303118034853024886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288306 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288308.P303118034853024886

/-!
# A288309: a(n) = 2*a(n-1) + 2*a(n-2) - 3*a(n-3), where a(0) = 2, a(1) = 4, a(2) = 8.

The programs for A288309, the canonical program `A288309.P8339837292980398433` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288309 has offset 0).

The definition of A288309 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+2*a(n-2)-3*a(n-3)` (program `A288309.P8339837292980398433`, by `A288309.P8339837292980398433.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288309.P8647000070789678027

`ogf((2-4x^2)/(1-2x-2x^2+3x^3))`
-/

namespace A288309.P8647000070789678027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -4] [1, -2, -2, 3] n

end

end A288309.P8647000070789678027

namespace A288309

/-- `ogf((2-4x^2)/(1-2x-2x^2+3x^3))` -/
def P8647000070789678027.Spec : Prop :=
  ∀ n, P8647000070789678027.a n = A288309 n

/-- Found by the tactic `generating_function`. -/
theorem P8647000070789678027.correct : P8647000070789678027.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288309, Nat.add_sub_cancel, A288309.P8647000070789678027.a, A288309.P8339837292980398433.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288309

/-! ## A288309.P8339837292980398433

`2*a(n-1)+2*a(n-2)-3*a(n-3)` with `a(0)=2, a(1)=4, a(2)=8`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288309

/-- `2*a(n-1)+2*a(n-2)-3*a(n-3)` -/
def P8339837292980398433.Spec : Prop :=
  ∀ n, P8339837292980398433.a n = A288309 n

theorem P8339837292980398433.correct : P8339837292980398433.Spec := by
  intro n
  simp only [A288309]

end A288309

/-! ## A288309.P14645383794521106763

`∑[ogf((-2+4x^2)/(-1+x+3x^2))]`
-/

namespace A288309.P14645383794521106763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -4] [1, -1, -3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288309.P14645383794521106763

namespace A288309

/-- `∑[ogf((-2+4x^2)/(-1+x+3x^2))]` -/
def P14645383794521106763.Spec : Prop :=
  ∀ n, P14645383794521106763.a n = A288309 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14645383794521106763.correct : P14645383794521106763.Spec := by
  sequence_tactic Tactics.keepers_merged [A288309] [A288309.P14645383794521106763.f1, A288309.P14645383794521106763.a, A288309.P8339837292980398433.a] []

end A288309

/-! ## A288309.P5145423955786641013

`3*a(n-2)+a(n-1)-2` with `a(0)=2, a(1)=4`
-/

namespace A288309.P5145423955786641013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  3 * a (n - 2) + (a (n - 1) - 2)

end

end A288309.P5145423955786641013

namespace A288309

/-- `3*a(n-2)+a(n-1)-2` -/
def P5145423955786641013.Spec : Prop :=
  ∀ n, P5145423955786641013.a n = A288309 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5145423955786641013.correct : P5145423955786641013.Spec := by
  sequence_tactic Tactics.keepers_merged [A288309] [A288309.P5145423955786641013.a, A288309.P8339837292980398433.a] []

end A288309

/-! ## A288309.P14332678526096170005

`3*a(n-2)-(2-a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A288309.P14332678526096170005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  3 * a (n - 2) - (2 - a (n - 1))

end

end A288309.P14332678526096170005

namespace A288309

/-- `3*a(n-2)-(2-a(n-1))` -/
def P14332678526096170005.Spec : Prop :=
  ∀ n, P14332678526096170005.a n = A288309 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14332678526096170005.correct : P14332678526096170005.Spec := by
  sequence_tactic Tactics.keepers_merged [A288309] [A288309.P14332678526096170005.a, A288309.P8339837292980398433.a] []

end A288309

/-! ## A288309.P5123638792604012372

`∑[a(n-1)+lcm(6, a(n-2))]` with `a(0)=2, a(1)=2, a(2)=4`
-/

namespace A288309.P5123638792604012372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 4] fun n f1 =>
  f1 (n - 1) + Nat.lcm 6 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288309.P5123638792604012372

namespace A288309

/-- `∑[a(n-1)+lcm(6, a(n-2))]` -/
def P5123638792604012372.Spec : Prop :=
  ∀ n, (P5123638792604012372.a n : ℤ) = A288309 n

end A288309

/-! ## A288309.P9067492469795461539

`a(n-1)+a(n-2)+a(n-2)+a(n-2)-2` with `a(0)=2, a(1)=4`
-/

namespace A288309.P9067492469795461539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 2) + (a (n - 2) - 2)))

end

end A288309.P9067492469795461539

namespace A288309

/-- `a(n-1)+a(n-2)+a(n-2)+a(n-2)-2` -/
def P9067492469795461539.Spec : Prop :=
  ∀ n, P9067492469795461539.a n = A288309 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9067492469795461539.correct : P9067492469795461539.Spec := by
  sequence_tactic Tactics.keepers_merged [A288309] [A288309.P9067492469795461539.a, A288309.P8339837292980398433.a] []

end A288309

/-! ## A288309.P11227874240826059573

`a(n-1)-(2-a(n-2)-a(n-2)-a(n-2))` with `a(0)=2, a(1)=4`
-/

namespace A288309.P11227874240826059573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 1) - (2 - a (n - 2) - a (n - 2) - a (n - 2))

end

end A288309.P11227874240826059573

namespace A288309

/-- `a(n-1)-(2-a(n-2)-a(n-2)-a(n-2))` -/
def P11227874240826059573.Spec : Prop :=
  ∀ n, P11227874240826059573.a n = A288309 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11227874240826059573.correct : P11227874240826059573.Spec := by
  sequence_tactic Tactics.keepers_merged [A288309] [A288309.P11227874240826059573.a, A288309.P8339837292980398433.a] []

end A288309

/-! ## A288309.P12583698219253045760

`2/3*A019525(n+2)`
-/

namespace A288309.P12583698219253045760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A019525 (n + 2) : ℚ)

end

end A288309.P12583698219253045760

namespace A288309

/-- `2/3*A019525(n+2)` -/
def P12583698219253045760.Spec : Prop :=
  ∀ n, P12583698219253045760.a n = (A288309 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12583698219253045760.correct : P12583698219253045760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288309] [A288309.P12583698219253045760.a, A288309.P8339837292980398433.a] [A019525, A019525.P346191500954382354.a]

end A288309

/-! ## A288309.P2277580669467585189

`2*(A006138(n+1)+1)/3`
-/

namespace A288309.P2277580669467585189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A006138 (n + 1) + 1 : ℚ) / 3)

end

end A288309.P2277580669467585189

namespace A288309

/-- `2*(A006138(n+1)+1)/3` -/
def P2277580669467585189.Spec : Prop :=
  ∀ n, P2277580669467585189.a n = (A288309 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2277580669467585189.correct : P2277580669467585189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288309] [A288309.P2277580669467585189.a, A288309.P8339837292980398433.a] [A006138, A006138.P15860689588633707279.a]

end A288309

/-! ## A288309.P14853074977657464007

`A006138(n)+A099232(n)+1`
-/

namespace A288309.P14853074977657464007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006138 n + (A099232 n + 1)

end

end A288309.P14853074977657464007

namespace A288309

/-- `A006138(n)+A099232(n)+1` -/
def P14853074977657464007.Spec : Prop :=
  ∀ n, P14853074977657464007.a n = A288309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14853074977657464007.correct : P14853074977657464007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288309] [A288309.P14853074977657464007.a, A288309.P8339837292980398433.a] [A006138, A006138.P15860689588633707279.a, A099232, A099232.P8825957034618178774.a]

end A288309

/-! ## A288309.P1569210613688798167

`A099232(n)+A019525(n+1)`
-/

namespace A288309.P1569210613688798167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099232 n + A019525 (n + 1)

end

end A288309.P1569210613688798167

namespace A288309

/-- `A099232(n)+A019525(n+1)` -/
def P1569210613688798167.Spec : Prop :=
  ∀ n, P1569210613688798167.a n = A288309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1569210613688798167.correct : P1569210613688798167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288309] [A288309.P1569210613688798167.a, A288309.P8339837292980398433.a] [A019525, A019525.P346191500954382354.a, A099232, A099232.P8825957034618178774.a]

end A288309

/-! ## A288309.P3124840971630317209

`A019485(n)+1-A006138(n)`
-/

namespace A288309.P3124840971630317209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019485 n + (1 - A006138 n)

end

end A288309.P3124840971630317209

namespace A288309

/-- `A019485(n)+1-A006138(n)` -/
def P3124840971630317209.Spec : Prop :=
  ∀ n, P3124840971630317209.a n = A288309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3124840971630317209.correct : P3124840971630317209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288309] [A288309.P3124840971630317209.a, A288309.P8339837292980398433.a] [A006138, A006138.P15860689588633707279.a, A019485, A019485.P444702835424916875.a]

end A288309

/-! ## A288309.P3082350240629539695

`∑[A006130(n+1)]+2-A105476(n+1)`
-/

namespace A288309.P3082350240629539695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006130 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A105476 (n + 1))

end

end A288309.P3082350240629539695

namespace A288309

/-- `∑[A006130(n+1)]+2-A105476(n+1)` -/
def P3082350240629539695.Spec : Prop :=
  ∀ n, P3082350240629539695.a n = A288309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3082350240629539695.correct : P3082350240629539695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288309] [A288309.P3082350240629539695.f1, A288309.P3082350240629539695.a, A288309.P8339837292980398433.a] [A006130, A006130.P11919030218141454006.a, A105476, A105476.P5613325516819084270.a]

end A288309

/-!
# A288311: Number of steps, reduced mod n, to reach 1 in the Collatz 3x+1 problem, or -1 if 1 is never reached.

The programs for A288311, there is no canonical definition to state claims against.
-/

/-! ## A288311.P12397337707288900482

`A006577(n+1)%(n+1)`
-/

namespace A288311.P12397337707288900482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006577 (n + 1)) (n + 1 : ℤ)

end

end A288311.P12397337707288900482

/-! ## A288311.P5652209903473182076

`(A008908(1+n)-1)%(n+1)`
-/

namespace A288311.P5652209903473182076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008908 (1 + n) - 1) (n + 1 : ℤ)

end

end A288311.P5652209903473182076

/-! ## A288311.P486649692237520754

`(A058261(n)/(n+1))%(n+1)`
-/

namespace A288311.P486649692237520754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A058261 n : ℚ) / (n + 1 : ℚ))) (n + 1 : ℤ)

end

end A288311.P486649692237520754

/-! ## A288311.P3047165025193963943

`A023443(A008908(n+1))%(n+1)`
-/

namespace A288311.P3047165025193963943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023443 (A008908 (n + 1)).toNat) (n + 1 : ℤ)

end

end A288311.P3047165025193963943

/-! ## A288311.P17904500902535570477

`A289207(A008908(n+1)+1)%(n+1)`
-/

namespace A288311.P17904500902535570477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289207 (A008908 (n + 1) + 1).toNat) (n + 1 : ℤ)

end

end A288311.P17904500902535570477

/-! ## A288311.P17170827219681772609

`(A139399(n+1)+A130130(n))%(n+1)`
-/

namespace A288311.P17170827219681772609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139399 (n + 1) + A130130 n) (n + 1 : ℤ)

end

end A288311.P17170827219681772609

/-! ## A288311.P6888659618775188171

`(A222597(n+1)+A076228(n+1))%(n+1)`
-/

namespace A288311.P6888659618775188171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222597 (n + 1) + A076228 (n + 1)) (n + 1 : ℤ)

end

end A288311.P6888659618775188171

/-! ## A288311.P1120271711814044064

`A008908(A006370(n+1))%(n+1)`
-/

namespace A288311.P1120271711814044064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008908 (A006370 (n + 1)).toNat) (n + 1 : ℤ)

end

end A288311.P1120271711814044064

/-! ## A288311.P12057919511635174662

`A344276(3*(n+1))%(n+1)`
-/

namespace A288311.P12057919511635174662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A344276 (3 * (n + 1))) (n + 1 : ℤ)

end

end A288311.P12057919511635174662

/-! ## A288311.P17151475489427788230

`A112695(4*(n+1))%(n+1)`
-/

namespace A288311.P17151475489427788230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112695 (4 * (n + 1))) (n + 1 : ℤ)

end

end A288311.P17151475489427788230

/-! ## A288311.P11769197923879012208

`A139399(4*(1+n))%(n+1)`
-/

namespace A288311.P11769197923879012208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139399 (4 * (1 + n))) (n + 1 : ℤ)

end

end A288311.P11769197923879012208

/-! ## A288311.P7083540323053641005

`A210516(∑[n]+1)%(n+1)`
-/

namespace A288311.P7083540323053641005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A210516 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (n + 1 : ℤ)

end

end A288311.P7083540323053641005

/-!
# A288312: Number of endofunctions on [2n] such that the image size equals n.

The programs for A288312, the canonical program `A288312.P1008083392219410321` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288312 has offset 0).

The definition of A288312 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288312.P1008083392219410321

`A090657(C(2*n+1, 2)+n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288312

/-- `A090657(C(2*n+1, 2)+n)` -/
def P1008083392219410321.Spec : Prop :=
  ∀ n, P1008083392219410321.a n = A288312 n

theorem P1008083392219410321.correct : P1008083392219410321.Spec := by
  intro n
  simp only [A288312]

end A288312

/-! ## A288312.P3667179841293255806

`A219859(C(2*n+1, 2)+n)`
-/

namespace A288312.P3667179841293255806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219859 (Nat.choose (2 * n + 1) 2 + n)

end

end A288312.P3667179841293255806

namespace A288312

/-- `A219859(C(2*n+1, 2)+n)` -/
def P3667179841293255806.Spec : Prop :=
  ∀ n, P3667179841293255806.a n = A288312 n

end A288312

/-! ## A288312.P7586070530375763895

`A090657(∑[4*n])`
-/

namespace A288312.P7586070530375763895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090657 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288312.P7586070530375763895

namespace A288312

/-- `A090657(∑[4*n])` -/
def P7586070530375763895.Spec : Prop :=
  ∀ n, P7586070530375763895.a n = A288312 n

end A288312

/-! ## A288312.P6480438586301753272

`n!*A124103(n)`
-/

namespace A288312.P6480438586301753272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A124103 n

end

end A288312.P6480438586301753272

namespace A288312

/-- `n!*A124103(n)` -/
def P6480438586301753272.Spec : Prop :=
  ∀ n, P6480438586301753272.a n = A288312 n

end A288312

/-! ## A288312.P10718490194683549778

`(1+n)*A390727(n)`
-/

namespace A288312.P10718490194683549778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A390727 n

end

end A288312.P10718490194683549778

namespace A288312

/-- `(1+n)*A390727(n)` -/
def P10718490194683549778.Spec : Prop :=
  ∀ n, P10718490194683549778.a n = A288312 n

end A288312

/-!
# A288313: Let b(k) denote A056240(k); the sequence lists numbers b(2*n) where for all m > n, b(2*m) > b(2*n).

The programs for A288313, the canonical program `A288313.P13212366983752349706` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288313 has offset 1).

The definition of A288313 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288313.P1930283603343842253

`A112773(n+1)-C(2, n)`
-/

namespace A288313.P1930283603343842253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112773 (n + 1) - (Nat.choose 2 n : ℤ)

end

end A288313.P1930283603343842253

namespace A288313

/-- `A112773(n+1)-C(2, n)` -/
def P1930283603343842253.Spec : Prop :=
  ∀ n, P1930283603343842253.a n = A288313 (n + 1)

end A288313

/-! ## A288313.P2596130114123937496

`A176003(n+1)-C(2, n)+2`
-/

namespace A288313.P2596130114123937496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176003 (n + 1) - (Nat.choose 2 n : ℤ) + 2

end

end A288313.P2596130114123937496

namespace A288313

/-- `A176003(n+1)-C(2, n)+2` -/
def P2596130114123937496.Spec : Prop :=
  ∀ n, P2596130114123937496.a n = A288313 (n + 1)

end A288313

/-! ## A288313.P10677953440358482547

`3*A008578(1+n)-C(2, n)`
-/

namespace A288313.P10677953440358482547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A008578 (1 + n) - (Nat.choose 2 n : ℤ)

end

end A288313.P10677953440358482547

namespace A288313

/-- `3*A008578(1+n)-C(2, n)` -/
def P10677953440358482547.Spec : Prop :=
  ∀ n, P10677953440358482547.a n = A288313 (n + 1)

end A288313

/-! ## A288313.P13212366983752349706

`3*A000040(n%a(n-1))` with `a(0)=2, a(1)=4, a(2)=8`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288313

/-- `3*A000040(n%a(n-1))` -/
def P13212366983752349706.Spec : Prop :=
  ∀ n, P13212366983752349706.a n = A288313 (n + 1)

theorem P13212366983752349706.correct : P13212366983752349706.Spec := by
  intro n
  simp only [A288313, Nat.add_sub_cancel]

end A288313

/-! ## A288313.P9518501129454430459

`A112773(n+1)-A130713(n)`
-/

namespace A288313.P9518501129454430459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112773 (n + 1) - A130713 n

end

end A288313.P9518501129454430459

namespace A288313

/-- `A112773(n+1)-A130713(n)` -/
def P9518501129454430459.Spec : Prop :=
  ∀ n, P9518501129454430459.a n = A288313 (n + 1)

end A288313

/-! ## A288313.P2457109574454619290

`record[3*A006530(n+1)-C(2, n)]`
-/

namespace A288313.P2457109574454619290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006530 (n + 1) - (Nat.choose 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288313.P2457109574454619290

namespace A288313

/-- `record[3*A006530(n+1)-C(2, n)]` -/
def P2457109574454619290.Spec : Prop :=
  ∀ n, P2457109574454619290.a n = A288313 (n + 1)

end A288313

/-! ## A288313.P8799754618529938489

`record[3*A020639(n+1)-C(2, n)]`
-/

namespace A288313.P8799754618529938489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A020639 (n + 1) - (Nat.choose 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288313.P8799754618529938489

namespace A288313

/-- `record[3*A020639(n+1)-C(2, n)]` -/
def P8799754618529938489.Spec : Prop :=
  ∀ n, P8799754618529938489.a n = A288313 (n + 1)

end A288313

/-! ## A288313.P3226827573961900226

`record[n/a(A001222(n))]-C(2, n)` with `a(0)=3`
-/

namespace A288313.P3226827573961900226
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3] fun n f1 =>
  (n : ℚ) / f1 (A001222 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (Nat.choose 2 n : ℚ)

end

end A288313.P3226827573961900226

namespace A288313

/-- `record[n/a(A001222(n))]-C(2, n)` -/
def P3226827573961900226.Spec : Prop :=
  ∀ n, P3226827573961900226.a n = (A288313 (n + 1) : ℚ)

end A288313

/-! ## A288313.P3105317059878788466

`record[A304753(n+2)-char[2]]`
-/

namespace A288313.P3105317059878788466
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304753 (n + 2) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288313.P3105317059878788466

namespace A288313

/-- `record[A304753(n+2)-char[2]]` -/
def P3105317059878788466.Spec : Prop :=
  ∀ n, P3105317059878788466.a n = A288313 (n + 1)

end A288313

/-!
# A288314: Fixed point of the mapping 00->0001, 1->00, starting with 00.

The programs for A288314, there is no canonical definition to state claims against.
-/

/-! ## A288314.P8867529093454386760

`Δ[fp[A288316(n+1)]]`
-/

namespace A288314.P8867529093454386760
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288316 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288314.P8867529093454386760

/-! ## A288314.P14184626393767523989

`char[A288316(1+n)-1]`
-/

namespace A288314.P14184626393767523989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288316 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288314.P14184626393767523989

/-! ## A288314.P7386144559491028322

`char[comp[A288315(1+n)-1]]`
-/

namespace A288314.P7386144559491028322
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288315 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288314.P7386144559491028322

/-! ## A288314.P5858704610154659086

`char[abs(A288316(Δ[n²]-n)-1)]`
-/

namespace A288314.P5858704610154659086
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288316 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288314.P5858704610154659086

/-! ## A288314.P18330817623486975607

`xor(1, char[A288315(Δ[n²]-n)-1])`
-/

namespace A288314.P18330817623486975607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288315 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A288314.P18330817623486975607

/-! ## A288314.P1272501610193820710

`A156258(Δ[comp[A288316(n+1)+n]]+1)`
-/

namespace A288314.P1272501610193820710
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288316 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156258 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288314.P1272501610193820710

/-! ## A288314.P5850685932670341560

`1-A088705(Δ[comp[A288316(n+1)+n]])`
-/

namespace A288314.P5850685932670341560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288316 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A088705 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288314.P5850685932670341560

/-! ## A288314.P8761731584984866357

`char[A023443(comp[A288315(n+1)])]`
-/

namespace A288314.P8761731584984866357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288315 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288314.P8761731584984866357

/-!
# A288315: Positions of 0 in A288314; complement of A288316.

The programs for A288315, there is no canonical definition to state claims against.
-/

/-! ## A288315.P5273463234584542348

`comp[A288316(1+n)-1]+1`
-/

namespace A288315.P5273463234584542348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288316 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288315.P5273463234584542348

/-! ## A288315.P351088403460510065

`eq[0, A288314(1+n)]+1`
-/

namespace A288315.P351088403460510065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288315.P351088403460510065

/-! ## A288315.P644725788511303999

`record[n+1-A288314(n+1)*(n+1)²]`
-/

namespace A288315.P644725788511303999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288314 (n + 1) * ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288315.P644725788511303999

/-! ## A288315.P1320785503095551546

`a(n-1)+A288314(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A288315.P1320785503095551546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A288314 (a (n - 1) + 1).toNat + 1)

end

end A288315.P1320785503095551546

/-! ## A288315.P2115986830097228160

`lt[A000290(n)*A288314(n+1), 1]+1`
-/

namespace A288315.P2115986830097228160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n * A288314 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288315.P2115986830097228160

/-! ## A288315.P13698277760566973164

`lt[A075326(n)*A288314(n+1), 1]+1`
-/

namespace A288315.P13698277760566973164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075326 n * A288314 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288315.P13698277760566973164

/-! ## A288315.P5792859827334226804

`eq[A028310(n)-n, A288314(A028310(n))]`
-/

namespace A288315.P5792859827334226804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288315.P5792859827334226804

/-! ## A288315.P9166680377916478293

`lt[A080580(n+2)*A288314(n+1), 1]+1`
-/

namespace A288315.P9166680377916478293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080580 (n + 2) * A288314 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288315.P9166680377916478293

/-! ## A288315.P15763724248367977414

`eq[A000007(n), A288314(A028310(n))]`
-/

namespace A288315.P15763724248367977414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288315.P15763724248367977414

/-! ## A288315.P11030241387236919901

`lt[A178997(n+4)*A288314(n+1), 1]+1`
-/

namespace A288315.P11030241387236919901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178997 (n + 4) * A288314 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288315.P11030241387236919901

/-! ## A288315.P3484412398303877106

`lt[A288314(A065033(2*n)+1), 1]+1`
-/

namespace A288315.P3484412398303877106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A065033 (2 * n) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288315.P3484412398303877106

/-! ## A288315.P8967457064991799119

`record[A288314(A126759(n))+A126759(n)]`
-/

namespace A288315.P8967457064991799119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A126759 n).toNat + A126759 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288315.P8967457064991799119

/-! ## A288315.P3354817531863256047

`lt[A257591(n+1)*A288314(n+1), 1]+1`
-/

namespace A288315.P3354817531863256047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257591 (n + 1) * A288314 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288315.P3354817531863256047

/-! ## A288315.P13681107366479463526

`record[(n+1)/A279337(n*A288314(n+1)+1)]`
-/

namespace A288315.P13681107366479463526
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A279337 ((n : ℤ) * A288314 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288315.P13681107366479463526

/-! ## A288315.P10948181113407910314

`record[A288314(A003963(n+1))+A003963(n+1)]`
-/

namespace A288315.P10948181113407910314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A003963 (n + 1)).toNat + A003963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288315.P10948181113407910314

/-! ## A288315.P4644868475861109210

`record[A288314(A020986(n))+A020986(n)]`
-/

namespace A288315.P4644868475861109210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A020986 n).toNat + A020986 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288315.P4644868475861109210

/-!
# A288316: Positions of 1 in A288314; complement of A288315.

The programs for A288316, there is no canonical definition to state claims against.
-/

/-! ## A288316.P14571718057579316110

`comp[A288315(1+n)-1]+1`
-/

namespace A288316.P14571718057579316110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288315 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288316.P14571718057579316110

/-! ## A288316.P16780972415337415840

`eq[1, A288314(n+1)]+1`
-/

namespace A288316.P16780972415337415840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288316.P16780972415337415840

/-! ## A288316.P3429911999588447954

`record[(n+4)*A288314(n+4)]`
-/

namespace A288316.P3429911999588447954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℤ) * A288314 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288316.P3429911999588447954

/-! ## A288316.P13997705813918693789

`eq[1, A288314(A028310(n))]`
-/

namespace A288316.P13997705813918693789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288314 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288316.P13997705813918693789

/-! ## A288316.P4024430166322575913

`filter[A090964(n), A288314(#)]`
-/

namespace A288316.P4024430166322575913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P4024430166322575913

/-! ## A288316.P15799991420213686692

`filter[A092486(n), A288314(#)]`
-/

namespace A288316.P15799991420213686692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P15799991420213686692

/-! ## A288316.P16167064565660793464

`filter[A116966(n), A288314(#)]`
-/

namespace A288316.P16167064565660793464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P16167064565660793464

/-! ## A288316.P3590251426324632616

`filter[A133259(n), A288314(#)]`
-/

namespace A288316.P3590251426324632616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P3590251426324632616

/-! ## A288316.P8308618432524663572

`filter[A140595(n), A288314(#)]`
-/

namespace A288316.P8308618432524663572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P8308618432524663572

/-! ## A288316.P12883917583762416172

`filter[A263449(n), A288314(#)]`
-/

namespace A288316.P12883917583762416172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P12883917583762416172

/-! ## A288316.P1127751680419332502

`filter[A263694(n), A288314(#)]`
-/

namespace A288316.P1127751680419332502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263694 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P1127751680419332502

/-! ## A288316.P6038363337895301742

`filter[A271830(n), A288314(#)]`
-/

namespace A288316.P6038363337895301742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P6038363337895301742

/-! ## A288316.P15187966908565966111

`filter[A271833(n), A288314(#)]`
-/

namespace A288316.P15187966908565966111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271833 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P15187966908565966111

/-! ## A288316.P3295403904675386775

`filter[A344180(n), A288314(#)]`
-/

namespace A288316.P3295403904675386775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P3295403904675386775

/-! ## A288316.P1168440609202689184

`filter[A014681(n+1), A288314(#)]`
-/

namespace A288316.P1168440609202689184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P1168440609202689184

/-! ## A288316.P10619007132497081049

`filter[A054027(n+1), A288314(#)]`
-/

namespace A288316.P10619007132497081049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P10619007132497081049

/-! ## A288316.P7422588854293171353

`filter[A055266(n+1), A288314(#)]`
-/

namespace A288316.P7422588854293171353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P7422588854293171353

/-! ## A288316.P8840030160486204218

`filter[A056699(n+1), A288314(#)]`
-/

namespace A288316.P8840030160486204218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P8840030160486204218

/-! ## A288316.P2112788878945799404

`filter[A064429(n+1), A288314(#)]`
-/

namespace A288316.P2112788878945799404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P2112788878945799404

/-! ## A288316.P13685297024710470029

`filter[A065164(n+1), A288314(#)]`
-/

namespace A288316.P13685297024710470029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288314 (f1 j).toNat = 1) n)

end

end A288316.P13685297024710470029

/-!
# A288317: a(n) = a(n-1) + 3*a(n-2) - 2*a(n-3) - a(n-4) for n >= 4, where a(0) = 2, a(1) = 4, a(2) = 7, a(3) = 12.

The programs for A288317, the canonical program `A288317.P18355073794416137575` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288317 has offset 0).

The definition of A288317 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` (program `A288317.P18355073794416137575`, by `A288317.P18355073794416137575.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288317.P5870605481212634589

`ogf((2+2x-3x^2-3x^3-x^4)/(1-x-3x^2+2x^3+x^4))`
-/

namespace A288317.P5870605481212634589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -3, -3, -1] [1, -1, -3, 2, 1] n

end

end A288317.P5870605481212634589

namespace A288317

/-- `ogf((2+2x-3x^2-3x^3-x^4)/(1-x-3x^2+2x^3+x^4))` -/
def P5870605481212634589.Spec : Prop :=
  ∀ n, P5870605481212634589.a n = A288317 n

/-- Found by the tactic `generating_function`. -/
theorem P5870605481212634589.correct : P5870605481212634589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288317, Nat.add_sub_cancel, A288317.P5870605481212634589.a, A288317.P18355073794416137575.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288317

/-! ## A288317.P18355073794416137575

`a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=2, a(1)=4, a(2)=7, a(3)=12, a(4)=22`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288317

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` -/
def P18355073794416137575.Spec : Prop :=
  ∀ n, P18355073794416137575.a n = A288317 n

theorem P18355073794416137575.correct : P18355073794416137575.Spec := by
  intro n
  simp only [A288317]

end A288317

/-! ## A288317.P490464505544947450

`∑[A008486(A188048(n))]-A052931(n)`
-/

namespace A288317.P490464505544947450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A188048 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A052931 n

end

end A288317.P490464505544947450

namespace A288317

/-- `∑[A008486(A188048(n))]-A052931(n)` -/
def P490464505544947450.Spec : Prop :=
  ∀ n, P490464505544947450.a n = A288317 n

end A288317

/-! ## A288317.P8491875540471599089

`∑[A003056(A150029(n)+2)]`
-/

namespace A288317.P8491875540471599089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A150029 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288317.P8491875540471599089

namespace A288317

/-- `∑[A003056(A150029(n)+2)]` -/
def P8491875540471599089.Spec : Prop :=
  ∀ n, P8491875540471599089.a n = A288317 n

end A288317

/-! ## A288317.P10341455150724702847

`A193832(A136775(n+1))+A008619(n)`
-/

namespace A288317.P10341455150724702847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193832 (A136775 (n + 1)).toNat + A008619 n

end

end A288317.P10341455150724702847

namespace A288317

/-- `A193832(A136775(n+1))+A008619(n)` -/
def P10341455150724702847.Spec : Prop :=
  ∀ n, P10341455150724702847.a n = A288317 n

end A288317

/-!
# A288318: Number T(n,k) of Dyck paths of semilength n such that each positive level has exactly k peaks; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A288318, there is no canonical definition to state claims against.
-/

/-! ## A288318.P14832636788074318052

`A166238(A341279(n)+A256268(n))`
-/

namespace A288318.P14832636788074318052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166238 (A341279 n + A256268 n).toNat

end

end A288318.P14832636788074318052

/-! ## A288318.P7166040991127219827

`and(A122287(A085771(n)), A174295(n))`
-/

namespace A288318.P7166040991127219827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A122287 (A085771 n).toNat) (A174295 n)

end

end A288318.P7166040991127219827

/-! ## A288318.P6415181115948220765

`A325678(and(A141715(n), A277031(n)))`
-/

namespace A288318.P6415181115948220765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325678 (Int.land (A141715 n) (A277031 n)).toNat

end

end A288318.P6415181115948220765

/-! ## A288318.P6955841423218074221

`A051731(n+1)*A122287(A085771(n))`
-/

namespace A288318.P6955841423218074221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A122287 (A085771 n).toNat

end

end A288318.P6955841423218074221

/-! ## A288318.P14766461061561541467

`A130027(n+1)*A373585(A076295(n))`
-/

namespace A288318.P14766461061561541467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130027 (n + 1) * A373585 (A076295 n).toNat

end

end A288318.P14766461061561541467

/-!
# A288319: Number of Dyck paths of semilength n such that each positive level has exactly three peaks.

The programs for A288319, there is no canonical definition to state claims against.
-/

/-! ## A288319.P13683877280517515678

`A288318(∑[floor(2/(n+1)+n)])`
-/

namespace A288319.P13683877280517515678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / (n + 1 : ℚ) + (n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288318 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A288319.P13683877280517515678

/-! ## A288319.P8219011724775648177

`A288318(∑[n]+3)+A000007(n)`
-/

namespace A288319.P8219011724775648177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288318 (∑ j ∈ Finset.range (n + 1), f1 j + 3) + A000007 n

end

end A288319.P8219011724775648177

/-! ## A288319.P2440533645024126101

`floor(A288318(A152950(n+1))+acot(n))`
-/

namespace A288319.P2440533645024126101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A288318 (A152950 (n + 1)).toNat : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A288319.P2440533645024126101

/-! ## A288319.P13604796720398033591

`C(A288318(A152950(n+1)), -A057428(n))`
-/

namespace A288319.P13604796720398033591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A288318 (A152950 (n + 1)).toNat).toNat (-A057428 n).toNat

end

end A288319.P13604796720398033591

/-! ## A288319.P2214703836572663092

`A054977(n)+A288318(A152950(n+1))-1`
-/

namespace A288319.P2214703836572663092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n + (A288318 (A152950 (n + 1)).toNat - 1)

end

end A288319.P2214703836572663092

/-! ## A288319.P14778004260104185039

`A288318(A152950(n+1))+(A057428(n)+1)*A000108(n)`
-/

namespace A288319.P14778004260104185039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288318 (A152950 (n + 1)).toNat + (A057428 n + 1) * A000108 n

end

end A288319.P14778004260104185039

/-!
# A288320: Number of Dyck paths of semilength n such that each positive level has exactly four peaks.

The programs for A288320, there is no canonical definition to state claims against.
-/

/-! ## A288320.P5067368996648207195

`A288318(A145018(n+1)%A344184(n+1))`
-/

namespace A288320.P5067368996648207195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288318 (Int.tmod (A145018 (n + 1)) (A344184 (n + 1))).toNat

end

end A288320.P5067368996648207195

/-! ## A288320.P12562266780172480499

`A030047(xor(A029359(n), A030036(n)))`
-/

namespace A288320.P12562266780172480499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030047 (Int.xor (A029359 n) (A030036 n)).toNat

end

end A288320.P12562266780172480499

/-!
# A288321: Number of Dyck paths of semilength n such that each positive level has exactly five peaks.

The programs for A288321, there is no canonical definition to state claims against.
-/

/-! ## A288321.P15663840440634660681

`A288318(∑[n]+5)`
-/

namespace A288321.P15663840440634660681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288318 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A288321.P15663840440634660681

/-! ## A288321.P3429691255580536182

`C(A034367(n+1), A072137(A228887(n+1)))`
-/

namespace A288321.P3429691255580536182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A034367 (n + 1)).toNat (A072137 (A228887 (n + 1)).toNat).toNat

end

end A288321.P3429691255580536182

/-! ## A288321.P13847866144116614306

`C(A034371(n+1), A072137(A228887(n+1)))`
-/

namespace A288321.P13847866144116614306
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A034371 (n + 1)).toNat (A072137 (A228887 (n + 1)).toNat).toNat

end

end A288321.P13847866144116614306

/-! ## A288321.P15952232300919649233

`C(A316586(n+1), A010888(A214978(3*n+2)))`
-/

namespace A288321.P15952232300919649233
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A316586 (n + 1)).toNat (A010888 (A214978 (3 * n + 2)).toNat).toNat

end

end A288321.P15952232300919649233

/-!
# A288327: Decuple factorial, 10-factorial, n!10, n!!!!!!!!!!.

The programs for A288327, the canonical program `A288327.P17177818860395693115` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288327 has offset 0).

The definition of A288327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288327.P17177818860395693115

`n*a(n-10)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5, a(6)=6, a(7)=7, a(8)=8, a(9)=9`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288327

/-- `n*a(n-10)` -/
def P17177818860395693115.Spec : Prop :=
  ∀ n, (P17177818860395693115.a n : ℤ) = A288327 n

theorem P17177818860395693115.correct : P17177818860395693115.Spec := by
  intro n
  simp only [A288327]

end A288327

/-! ## A288327.P9862265535568305977

`(A000007(A000045(n))+n)*A213651(n)`
-/

namespace A288327.P9862265535568305977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 (A000045 n).toNat + (n : ℤ)) * A213651 n

end

end A288327.P9862265535568305977

namespace A288327

/-- `(A000007(A000045(n))+n)*A213651(n)` -/
def P9862265535568305977.Spec : Prop :=
  ∀ n, P9862265535568305977.a n = A288327 n

end A288327

/-! ## A288327.P12304131440233513745

`∏{e}[A000079(n), n*A213651(#)]`
-/

namespace A288327.P12304131440233513745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (n : ℤ) * A213651 (Nat.factorization (f1 n).natAbs p)

end

end A288327.P12304131440233513745

namespace A288327

/-- `∏{e}[A000079(n), n*A213651(#)]` -/
def P12304131440233513745.Spec : Prop :=
  ∀ n, P12304131440233513745.a n = A288327 n

end A288327

/-! ## A288327.P7668700771664624024

`gcd(A114800(A114806(n)), A230101(n))`
-/

namespace A288327.P7668700771664624024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114800 (A114806 n).toNat) (A230101 n)

end

end A288327.P7668700771664624024

namespace A288327

/-- `gcd(A114800(A114806(n)), A230101(n))` -/
def P7668700771664624024.Spec : Prop :=
  ∀ n, (P7668700771664624024.a n : ℤ) = A288327 n

end A288327

/-! ## A288327.P14108573257923664805

`n^A059995(n)^A005555(n)*A051801(n)`
-/

namespace A288327.P14108573257923664805
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) ^ ((A059995 n : ℚ) ^ (A005555 n : ℤ) : ℝ) * (A051801 n : ℝ)

end

end A288327.P14108573257923664805

namespace A288327

/-- `n^A059995(n)^A005555(n)*A051801(n)` -/
def P14108573257923664805.Spec : Prop :=
  ∀ n, P14108573257923664805.a n = (A288327 n : ℝ)

end A288327

/-!
# A288328: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 441", based on the 5-celled von Neumann neighborhood.

The programs for A288328, there is no canonical definition to state claims against.
-/

/-! ## A288328.P18189627195275462319

`A007088(A288330(n))`
-/

namespace A288328.P18189627195275462319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288330 n).toNat

end

end A288328.P18189627195275462319

/-! ## A288328.P2752274089780566780

`A185544(2*A288330(n))`
-/

namespace A288328.P2752274089780566780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288330 n).toNat

end

end A288328.P2752274089780566780

/-!
# A288329: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 441", based on the 5-celled von Neumann neighborhood.

The programs for A288329, there is no canonical definition to state claims against.
-/

/-! ## A288329.P11535434152027573912

`A007088(A288331(n))`
-/

namespace A288329.P11535434152027573912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288331 n).toNat

end

end A288329.P11535434152027573912

/-! ## A288329.P10194946764962347551

`A185544(2*A288331(n))`
-/

namespace A288329.P10194946764962347551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288331 n).toNat

end

end A288329.P10194946764962347551

/-!
# A288330: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 441", based on the 5-celled von Neumann neighborhood.

The programs for A288330, there is no canonical definition to state claims against.
-/

/-! ## A288330.P15492251674570572716

`xor(A281754(n), A351074(A001970(2*n)))`
-/

namespace A288330.P15492251674570572716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A281754 n) (A351074 (A001970 (2 * n)).toNat)

end

end A288330.P15492251674570572716

/-! ## A288330.P15425591143904453731

`A288770(n)-A000122(A029744(3*(n+1)))`
-/

namespace A288330.P15425591143904453731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n - A000122 (A029744 (3 * (n + 1))).toNat

end

end A288330.P15425591143904453731

/-!
# A288332: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 443", based on the 5-celled von Neumann neighborhood.

The programs for A288332, there is no canonical definition to state claims against.
-/

/-! ## A288332.P15931297484187252157

`A007088(A288334(n))`
-/

namespace A288332.P15931297484187252157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288334 n).toNat

end

end A288332.P15931297484187252157

/-! ## A288332.P11371023753584398522

`A185544(2*A288334(n))`
-/

namespace A288332.P11371023753584398522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288334 n).toNat

end

end A288332.P11371023753584398522

/-! ## A288332.P461524525426440997

`A288588(n^A133037(n))`
-/

namespace A288332.P461524525426440997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288588 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A133037 n : ℤ))).toNat

end

end A288332.P461524525426440997

/-!
# A288333: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 443", based on the 5-celled von Neumann neighborhood.

The programs for A288333, there is no canonical definition to state claims against.
-/

/-! ## A288333.P17184506469404424698

`A007088(A288335(n))`
-/

namespace A288333.P17184506469404424698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288335 n).toNat

end

end A288333.P17184506469404424698

/-! ## A288333.P4027078017775766963

`A185544(2*A288335(n))`
-/

namespace A288333.P4027078017775766963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288335 n).toNat

end

end A288333.P4027078017775766963

/-!
# A288334: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 443", based on the 5-celled von Neumann neighborhood.

The programs for A288334, there is no canonical definition to state claims against.
-/

/-! ## A288334.P386499657117267167

`A288590(n)-A335460((n+2)²)`
-/

namespace A288334.P386499657117267167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288590 n - A335460 ((n + 2) ^ 2)

end

end A288334.P386499657117267167

/-! ## A288334.P9114329196815806480

`A288137(gcd(n, ∑[n])%A288144(2*(n+2)))`
-/

namespace A288334.P9114329196815806480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288137 (Int.tmod (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) (A288144 (2 * (n + 2)))).toNat

end

end A288334.P9114329196815806480

/-! ## A288334.P125475164862657806

`A288137(n)-A028641(A203600(3*n+1))`
-/

namespace A288334.P125475164862657806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288137 n - A028641 (A203600 (3 * n + 1)).toNat

end

end A288334.P125475164862657806

/-!
# A288335: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 443", based on the 5-celled von Neumann neighborhood.

The programs for A288335, there is no canonical definition to state claims against.
-/

/-! ## A288335.P15334048171974645315

`A288591(n)-A335460((n+2)²)`
-/

namespace A288335.P15334048171974645315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288591 n - A335460 ((n + 2) ^ 2)

end

end A288335.P15334048171974645315

/-!
# A288336: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 446", based on the 5-celled von Neumann neighborhood.

The programs for A288336, there is no canonical definition to state claims against.
-/

/-! ## A288336.P644752808616112967

`A007088(A288338(n))`
-/

namespace A288336.P644752808616112967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288338 n).toNat

end

end A288336.P644752808616112967

/-! ## A288336.P11610519220369850655

`A103181(A338185(n+1))`
-/

namespace A288336.P11610519220369850655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103181 (A338185 (n + 1)).toNat

end

end A288336.P11610519220369850655

/-!
# A288337: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 446", based on the 5-celled von Neumann neighborhood.

The programs for A288337, there is no canonical definition to state claims against.
-/

/-! ## A288337.P1728274056638674475

`A289406(n)+A288012(n)-A288896(n)`
-/

namespace A288337.P1728274056638674475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A288896 n

end

end A288337.P1728274056638674475

/-! ## A288337.P2769729298347075123

`A289407(n)+A288013(n)-A288896(n)`
-/

namespace A288337.P2769729298347075123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A288896 n

end

end A288337.P2769729298347075123

/-! ## A288337.P9213379805426805970

`A288810(n)+A288806(n)-A288896(n)`
-/

namespace A288337.P9213379805426805970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288810 n + A288806 n - A288896 n

end

end A288337.P9213379805426805970

/-! ## A288337.P14526647416946239815

`A289376(n)+A288436(n)-A288896(n)`
-/

namespace A288337.P14526647416946239815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289376 n + A288436 n - A288896 n

end

end A288337.P14526647416946239815

/-! ## A288337.P15959938244390431123

`A289462(n)+A288765(n)-A288896(n)`
-/

namespace A288337.P15959938244390431123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289462 n + A288765 n - A288896 n

end

end A288337.P15959938244390431123

/-!
# A288338: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 446", based on the 5-celled von Neumann neighborhood.

The programs for A288338, there is no canonical definition to state claims against.
-/

/-! ## A288338.P992482482812698647

`A095121(n)+1-A288897(n)`
-/

namespace A288338.P992482482812698647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288897 n)

end

end A288338.P992482482812698647

/-! ## A288338.P1096361590767053335

`A288807(n)+A288811(n)-A288897(n)`
-/

namespace A288338.P1096361590767053335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288807 n + (A288811 n - A288897 n)

end

end A288338.P1096361590767053335

/-! ## A288338.P8473724097553683927

`A288808(n)+A288812(n)-A288897(n)`
-/

namespace A288338.P8473724097553683927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288808 n + (A288812 n - A288897 n)

end

end A288338.P8473724097553683927

/-! ## A288338.P14961064174737508557

`A126646(n)-A288897(n)%A126646(n)`
-/

namespace A288338.P14961064174737508557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A288897 n) (A126646 n)

end

end A288338.P14961064174737508557

/-! ## A288338.P15631020783817581624

`xor(A126646(n)%A286508(n), A288897(n))`
-/

namespace A288338.P15631020783817581624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A286508 n)) (A288897 n)

end

end A288338.P15631020783817581624

/-!
# A288339: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 446", based on the 5-celled von Neumann neighborhood.

The programs for A288339, there is no canonical definition to state claims against.
-/

/-! ## A288339.P914613241633798410

`A095121(n)+1-A288898(n)`
-/

namespace A288339.P914613241633798410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288898 n)

end

end A288339.P914613241633798410

/-! ## A288339.P4524792166341397599

`xor(record[A324713(n+1)], A288898(n))`
-/

namespace A288339.P4524792166341397599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288898 n)

end

end A288339.P4524792166341397599

/-! ## A288339.P1951152643884931278

`A052955(A004277(n))-A288898(n)`
-/

namespace A288339.P1951152643884931278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A288898 n

end

end A288339.P1951152643884931278

/-! ## A288339.P15977100033370200942

`A126646(n)+A000007(n)-A288898(n)`
-/

namespace A288339.P15977100033370200942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A000007 n - A288898 n

end

end A288339.P15977100033370200942

/-! ## A288339.P4805272971865341030

`A289041(n)+A288053(n)-A288898(n)`
-/

namespace A288339.P4805272971865341030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289041 n + A288053 n - A288898 n

end

end A288339.P4805272971865341030

/-! ## A288339.P14962784264180732987

`A288897(n)+A288338(n)-A288898(n)`
-/

namespace A288339.P14962784264180732987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288897 n + A288338 n - A288898 n

end

end A288339.P14962784264180732987

/-! ## A288339.P9749172772064977312

`A288906(n)+A288506(n)-A288898(n)`
-/

namespace A288339.P9749172772064977312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288906 n + A288506 n - A288898 n

end

end A288339.P9749172772064977312

/-! ## A288339.P17577613605942716842

`A289370(n)+A288197(n)-A288898(n)`
-/

namespace A288339.P17577613605942716842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289370 n + A288197 n - A288898 n

end

end A288339.P17577613605942716842

/-! ## A288339.P6403951113804381553

`A288807(n)+A288811(n)-A288898(n)`
-/

namespace A288339.P6403951113804381553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288807 n + (A288811 n - A288898 n)

end

end A288339.P6403951113804381553

/-! ## A288339.P14043832170226818942

`A288808(n)+A288812(n)-A288898(n)`
-/

namespace A288339.P14043832170226818942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288808 n + (A288812 n - A288898 n)

end

end A288339.P14043832170226818942

/-! ## A288339.P17609287492719311329

`A289530(n)+A288303(n)-A288898(n)`
-/

namespace A288339.P17609287492719311329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289530 n + A288303 n - A288898 n

end

end A288339.P17609287492719311329

/-! ## A288339.P7078769987258627439

`A288396(n)-(A288898(n)-A289966(n))`
-/

namespace A288339.P7078769987258627439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288396 n - (A288898 n - A289966 n)

end

end A288339.P7078769987258627439

/-! ## A288339.P12143390048476569898

`xor(A288898(n)%A095121(n), A126646(n))`
-/

namespace A288339.P12143390048476569898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A288898 n) (A095121 n)) (A126646 n)

end

end A288339.P12143390048476569898

/-! ## A288339.P11582764056902774765

`xor(A126646(n)%A175657(n), A288898(n))`
-/

namespace A288339.P11582764056902774765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A175657 n)) (A288898 n)

end

end A288339.P11582764056902774765

/-! ## A288339.P17979727265559574176

`A127330(A000124(n))-A288898(n)`
-/

namespace A288339.P17979727265559574176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A288898 n

end

end A288339.P17979727265559574176

/-!
# A288341: Expansion of 1 / ((1-x)^2*(1-x^2)*(1-x^3)*...*(1-x^6)).

The programs for A288341, the canonical program `A288341.P677461810220747952` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288341 has offset 0).

The definition of A288341 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288341.P3879856907027667427

`∑[A001402(n)]`
-/

namespace A288341.P3879856907027667427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001402 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288341.P3879856907027667427

namespace A288341

/-- `∑[A001402(n)]` -/
def P3879856907027667427.Spec : Prop :=
  ∀ n, P3879856907027667427.a n = A288341 n

end A288341

/-! ## A288341.P677461810220747952

`∑[∑[A037145(n)]]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288341

/-- `∑[∑[A037145(n)]]` -/
def P677461810220747952.Spec : Prop :=
  ∀ n, P677461810220747952.a n = A288341 n

theorem P677461810220747952.correct : P677461810220747952.Spec := by
  intro n
  simp only [A288341]

end A288341

/-! ## A288341.P3061745747285129410

`A001402(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A288341.P3061745747285129410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001402 n + a (A023443 n).toNat

end

end A288341.P3061745747285129410

namespace A288341

/-- `A001402(n)+a(A023443(n))` -/
def P3061745747285129410.Spec : Prop :=
  ∀ n, P3061745747285129410.a n = A288341 n

end A288341

/-! ## A288341.P11997202503078204734

`A001402(n%A065042(n))+a(n-1)` with `a(0)=1`
-/

namespace A288341.P11997202503078204734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001402 (Int.tmod (n : ℤ) (A065042 n)).toNat + a (n - 1)

end

end A288341.P11997202503078204734

namespace A288341

/-- `A001402(n%A065042(n))+a(n-1)` -/
def P11997202503078204734.Spec : Prop :=
  ∀ n, P11997202503078204734.a n = A288341 n

end A288341

/-! ## A288341.P11005904218851150391

`∑[A026812(n+6)]`
-/

namespace A288341.P11005904218851150391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026812 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288341.P11005904218851150391

namespace A288341

/-- `∑[A026812(n+6)]` -/
def P11005904218851150391.Spec : Prop :=
  ∀ n, P11005904218851150391.a n = A288341 n

end A288341

/-! ## A288341.P9525161614889115613

`∑[A026813(n+7)-A026813(n)]`
-/

namespace A288341.P9525161614889115613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026813 (n + 7) - A026813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288341.P9525161614889115613

namespace A288341

/-- `∑[A026813(n+7)-A026813(n)]` -/
def P9525161614889115613.Spec : Prop :=
  ∀ n, P9525161614889115613.a n = A288341 n

end A288341

/-! ## A288341.P13350992793617749880

`∑[A008636(n)-A026813(n)]`
-/

namespace A288341.P13350992793617749880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008636 n - A026813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288341.P13350992793617749880

namespace A288341

/-- `∑[A008636(n)-A026813(n)]` -/
def P13350992793617749880.Spec : Prop :=
  ∀ n, P13350992793617749880.a n = A288341 n

end A288341

/-! ## A288341.P17580228958702191990

`∑[∑[A001996(n)]-A026813(n)]`
-/

namespace A288341.P17580228958702191990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001996 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A026813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288341.P17580228958702191990

namespace A288341

/-- `∑[∑[A001996(n)]-A026813(n)]` -/
def P17580228958702191990.Spec : Prop :=
  ∀ n, P17580228958702191990.a n = A288341 n

end A288341

/-! ## A288341.P4791563678101089877

`∑[A152146(A167614(n+2))]`
-/

namespace A288341.P4791563678101089877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A167614 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288341.P4791563678101089877

namespace A288341

/-- `∑[A152146(A167614(n+2))]` -/
def P4791563678101089877.Spec : Prop :=
  ∀ n, P4791563678101089877.a n = A288341 n

end A288341

/-!
# A288342: Expansion of 1 / ((1-x)^2*(1-x^2)*(1-x^3)*...*(1-x^7)).

The programs for A288342, there is no canonical definition to state claims against.
-/

/-! ## A288342.P4011440913887203513

`∑[A026813(n)+A001402(n)]`
-/

namespace A288342.P4011440913887203513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026813 n + A001402 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P4011440913887203513

/-! ## A288342.P13704887513208658981

`∑[A026813(n)+∑[A037145(n)]]`
-/

namespace A288342.P13704887513208658981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037145 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026813 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P13704887513208658981

/-! ## A288342.P1870779852555039619

`∑[∑[A266776(n)]-A026814(n)]`
-/

namespace A288342.P1870779852555039619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266776 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A026814 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P1870779852555039619

/-! ## A288342.P13006599404712373938

`∑[A026813(n+7)]`
-/

namespace A288342.P13006599404712373938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026813 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P13006599404712373938

/-! ## A288342.P7147373041772081130

`∑[A266770(2*n)]`
-/

namespace A288342.P7147373041772081130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266770 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P7147373041772081130

/-! ## A288342.P11171446409193893070

`A266770(n*2)+a(n-1)` with `a(0)=1`
-/

namespace A288342.P11171446409193893070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266770 (n * 2) + a (n - 1)

end

end A288342.P11171446409193893070

/-! ## A288342.P10532703368929684238

`∑[A008636(n)]`
-/

namespace A288342.P10532703368929684238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008636 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P10532703368929684238

/-! ## A288342.P717125698615127267

`∑[A008637(n)-A026814(n)]`
-/

namespace A288342.P717125698615127267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n - A026814 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P717125698615127267

/-! ## A288342.P7417498396507397130

`∑[∑[A001996(n)]]`
-/

namespace A288342.P7417498396507397130
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001996 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P7417498396507397130

/-! ## A288342.P14100426759396443794

`∑[A152157(A167614(n+2))]`
-/

namespace A288342.P14100426759396443794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152157 (A167614 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288342.P14100426759396443794

/-!
# A288343: Expansion of 1 / ((1-x)^2*(1-x^2)*(1-x^3)*...*(1-x^8)).

The programs for A288343, there is no canonical definition to state claims against.
-/

/-! ## A288343.P10167360103267258786

`∑[∑[A266776(n)]]`
-/

namespace A288343.P10167360103267258786
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266776 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288343.P10167360103267258786

/-! ## A288343.P7763924746414745617

`∑[∑[A266777(n)]-A026815(n)]`
-/

namespace A288343.P7763924746414745617
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266777 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A026815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288343.P7763924746414745617

/-! ## A288343.P16278103225103940927

`∑[A026814(8+n)]`
-/

namespace A288343.P16278103225103940927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026814 (8 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288343.P16278103225103940927

/-! ## A288343.P1736988646351077711

`∑[A008638(n)-A026815(n)]`
-/

namespace A288343.P1736988646351077711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008638 n - A026815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288343.P1736988646351077711

/-! ## A288343.P8604840844070539668

`∑[A008637(n)]`
-/

namespace A288343.P8604840844070539668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288343.P8604840844070539668

/-!
# A288344: Expansion of 1 / ((1-x)^2*(1-x^2)*(1-x^3)*...*(1-x^9)).

The programs for A288344, there is no canonical definition to state claims against.
-/

/-! ## A288344.P14538612427290355304

`∑[∑[A266777(n)]]`
-/

namespace A288344.P14538612427290355304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266777 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288344.P14538612427290355304

/-! ## A288344.P3217006281279521472

`∑[∑[A266778(n)]-A026816(n)]`
-/

namespace A288344.P3217006281279521472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266778 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A026816 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288344.P3217006281279521472

/-! ## A288344.P4696230490546533406

`∑[A026815(n+9)]`
-/

namespace A288344.P4696230490546533406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026815 (n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288344.P4696230490546533406

/-! ## A288344.P14050384111983778755

`record[A026815(n)+a(n-1)]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A288344.P14050384111983778755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n f1 =>
  A026815 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288344.P14050384111983778755

/-! ## A288344.P15330206449164425136

`∑[A266772(2*n)]`
-/

namespace A288344.P15330206449164425136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266772 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288344.P15330206449164425136

/-! ## A288344.P13515220486823048061

`∑[A008639(n)-A026816(n)]`
-/

namespace A288344.P13515220486823048061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008639 n - A026816 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288344.P13515220486823048061

/-! ## A288344.P17681857110009694575

`∑[A008638(n)]`
-/

namespace A288344.P17681857110009694575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008638 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288344.P17681857110009694575

/-!
# A288345: Expansion of 1 / ((1-x)^2*(1-x^2)*(1-x^3)*...*(1-x^10)).

The programs for A288345, there is no canonical definition to state claims against.
-/

/-! ## A288345.P188996069746974654

`∑[∑[A266778(n)]]`
-/

namespace A288345.P188996069746974654
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266778 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288345.P188996069746974654

/-! ## A288345.P1351178474303309175

`∑[A026816(10+n)]`
-/

namespace A288345.P1351178474303309175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026816 (10 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288345.P1351178474303309175

/-! ## A288345.P13197337373756215928

`A026816(n+10)+a(n-1)` with `a(0)=1`
-/

namespace A288345.P13197337373756215928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026816 (n + 10) + a (n - 1)

end

end A288345.P13197337373756215928

/-! ## A288345.P16337496576226853691

`∑[A212549(n+11)-A212550(n)]`
-/

namespace A288345.P16337496576226853691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212549 (n + 11) - A212550 (n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288345.P16337496576226853691

/-! ## A288345.P12467813949069365591

`∑[A008639(n)]`
-/

namespace A288345.P12467813949069365591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008639 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288345.P12467813949069365591

/-! ## A288345.P14278367676302969064

`A008639(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A288345.P14278367676302969064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008639 n + a (A023443 n).toNat

end

end A288345.P14278367676302969064

/-! ## A288345.P13548583276637840239

`a(n-1)+A008639(n)%A001986(n)` with `a(0)=1`
-/

namespace A288345.P13548583276637840239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A008639 n) (A001986 n)

end

end A288345.P13548583276637840239

/-!
# A288346: Median of 2^X + 2^Y where X and Y are independent random variables with B(n,1/2) distributions.

The programs for A288346, there is no canonical definition to state claims against.
-/

/-! ## A288346.P12325670919656559158

`record[A000005(∑[A002858(3*n+4)])]`
-/

namespace A288346.P12325670919656559158
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (3 * n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288346.P12325670919656559158

/-! ## A288346.P13546012320719987859

`A070319(A149884(n)+A034953(n+1))`
-/

namespace A288346.P13546012320719987859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070319 (A149884 n + A034953 (n + 1)).toNat

end

end A288346.P13546012320719987859

/-!
# A288347: Median of X^2 + Y^2 where X and Y are independent random variables with B(n, 1/2) distributions.

The programs for A288347, there is no canonical definition to state claims against.
-/

/-! ## A288347.P17005426764953132538

`∑[or(1, n)]+A103921(A221365(n))-1`
-/

namespace A288347.P17005426764953132538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A103921 (A221365 n).toNat - 1)

end

end A288347.P17005426764953132538

/-! ## A288347.P11350696768467873107

`A134868(or(A171714(n), A329643(n+1)))`
-/

namespace A288347.P11350696768467873107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134868 (Int.lor (A171714 n) (A329643 (n + 1))).toNat

end

end A288347.P11350696768467873107

/-! ## A288347.P15757354519889408775

`A000982(n+1)+A103921(A221365(n))-1`
-/

namespace A288347.P15757354519889408775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (n + 1) + (A103921 (A221365 n).toNat - 1)

end

end A288347.P15757354519889408775

/-! ## A288347.P3306140702173580244

`A001222(A141460(n+1))+A000217(n)+floor(n/2)`
-/

namespace A288347.P3306140702173580244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A141460 (n + 1)).toNat + (A000217 n + ⌊(n : ℚ) / 2⌋)

end

end A288347.P3306140702173580244

/-! ## A288347.P15684708100275410800

`A373810(A270452(n))`
-/

namespace A288347.P15684708100275410800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373810 (A270452 n).toNat

end

end A288347.P15684708100275410800

/-!
# A288348: Spherical growth function of the Lamplighter group L_2 with respect to the standard generators a, t.

The programs for A288348, the canonical program `A288348.P2043086715449896359` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288348 has offset 0).

The definition of A288348 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288348.P2043086715449896359

`ogf((1+2x-3x^3-3x^4+2x^6+x^7)/(1-x-3x^2+5x^4+3x^5-2x^6-3x^7-x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288348

/-- `ogf((1+2x-3x^3-3x^4+2x^6+x^7)/(1-x-3x^2+5x^4+3x^5-2x^6-3x^7-x^8))` -/
def P2043086715449896359.Spec : Prop :=
  ∀ n, P2043086715449896359.a n = A288348 n

theorem P2043086715449896359.correct : P2043086715449896359.Spec := by
  intro n
  simp only [A288348]

end A288348

/-! ## A288348.P2869744916575007198

`A286756(A147874(n+2))`
-/

namespace A288348.P2869744916575007198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286756 (A147874 (n + 2)).toNat

end

end A288348.P2869744916575007198

namespace A288348

/-- `A286756(A147874(n+2))` -/
def P2869744916575007198.Spec : Prop :=
  ∀ n, P2869744916575007198.a n = A288348 n

end A288348

/-! ## A288348.P7540062227055872394

`A286756(A126264(n+1))`
-/

namespace A288348.P7540062227055872394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286756 (A126264 (n + 1)).toNat

end

end A288348.P7540062227055872394

namespace A288348

/-- `A286756(A126264(n+1))` -/
def P7540062227055872394.Spec : Prop :=
  ∀ n, P7540062227055872394.a n = A288348 n

end A288348

/-! ## A288348.P17172859656711469340

`A000006(A355387(n+1))`
-/

namespace A288348.P17172859656711469340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A355387 (n + 1)).toNat

end

end A288348.P17172859656711469340

namespace A288348

/-- `A000006(A355387(n+1))` -/
def P17172859656711469340.Spec : Prop :=
  ∀ n, P17172859656711469340.a n = A288348 n

end A288348

/-!
# A288349: Partial sums of A059268.

The programs for A288349, the canonical program `A288349.P2654528822955700226` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288349 has offset 1).

The definition of A288349 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288349.P10353739935162932157

`∑[2^col(n)]`
-/

namespace A288349.P10353739935162932157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P10353739935162932157

namespace A288349

/-- `∑[2^col(n)]` -/
def P10353739935162932157.Spec : Prop :=
  ∀ n, (P10353739935162932157.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P13449881411009175529

`∑[gcd(2*T(n-1,k-1), T(n-1,k))]` with `a(0)=1`
-/

namespace A288349.P13449881411009175529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd (2 * SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P13449881411009175529

namespace A288349

/-- `∑[gcd(2*T(n-1,k-1), T(n-1,k))]` -/
def P13449881411009175529.Spec : Prop :=
  ∀ n, (P13449881411009175529.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P864682628436297097

`∑[or(2*T(n-1,k-1), T(n-1,k))]` with `a(0)=1`
-/

namespace A288349.P864682628436297097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lor (2 * SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P864682628436297097

namespace A288349

/-- `∑[or(2*T(n-1,k-1), T(n-1,k))]` -/
def P864682628436297097.Spec : Prop :=
  ∀ n, (P864682628436297097.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P10479480790569193165

`∑[or(T(n,k-1)+T(n-1,k-1), T(n-1,k))]` with `a(0)=1`
-/

namespace A288349.P10479480790569193165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lor (SequenceMachineLib.triLeft f1 n + SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P10479480790569193165

namespace A288349

/-- `∑[or(T(n,k-1)+T(n-1,k-1), T(n-1,k))]` -/
def P10479480790569193165.Spec : Prop :=
  ∀ n, (P10479480790569193165.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P4090137731239272723

`∑[or(2*T(n-1,k-1), T(n-2,k))]` with `a(0)=1, a(1)=1`
-/

namespace A288349.P4090137731239272723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Nat.lor (2 * SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp2 f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P4090137731239272723

namespace A288349

/-- `∑[or(2*T(n-1,k-1), T(n-2,k))]` -/
def P4090137731239272723.Spec : Prop :=
  ∀ n, (P4090137731239272723.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P1083239744531987049

`∑[char[∑[n]]+2*T(n-1,k-1)]` with `a(0)=1`
-/

namespace A288349.P1083239744531987049
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  (if ∃ j, f2 j = n then 1 else 0) + 2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P1083239744531987049

namespace A288349

/-- `∑[char[∑[n]]+2*T(n-1,k-1)]` -/
def P1083239744531987049.Spec : Prop :=
  ∀ n, (P1083239744531987049.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P12964812359652591330

`∑[T(n-1,k)-2*(T(n-2,k-1)-T(n-1,k-1))]` with `a(0)=1`
-/

namespace A288349.P12964812359652591330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n - 2 * (SequenceMachineLib.triUp2Left f1 n - SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P12964812359652591330

namespace A288349

/-- `∑[T(n-1,k)-2*(T(n-2,k-1)-T(n-1,k-1))]` -/
def P12964812359652591330.Spec : Prop :=
  ∀ n, P12964812359652591330.a n = A288349 (n + 1)

end A288349

/-! ## A288349.P4098378926464611787

`2^col(n)+a(n-1)` with `a(0)=1`
-/

namespace A288349.P4098378926464611787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triCol n + a (n - 1)

end

end A288349.P4098378926464611787

namespace A288349

/-- `2^col(n)+a(n-1)` -/
def P4098378926464611787.Spec : Prop :=
  ∀ n, (P4098378926464611787.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P17655899049117571600

`∑[round(sqrt((2*T(n-1,k-1))²+1))]` with `a(0)=1`
-/

namespace A288349.P17655899049117571600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.sqrt ((2 * SequenceMachineLib.triUpLeft f1 n) ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P17655899049117571600

namespace A288349

/-- `∑[round(sqrt((2*T(n-1,k-1))²+1))]` -/
def P17655899049117571600.Spec : Prop :=
  ∀ n, P17655899049117571600.a n = A288349 (n + 1)

end A288349

/-! ## A288349.P16918971125429532620

`∑[or(2*T(n-1,k-1), char[∑[n]])]` with `a(0)=1, a(1)=1`
-/

namespace A288349.P16918971125429532620
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Nat.lor (2 * SequenceMachineLib.triUpLeft f1 n) (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P16918971125429532620

namespace A288349

/-- `∑[or(2*T(n-1,k-1), char[∑[n]])]` -/
def P16918971125429532620.Spec : Prop :=
  ∀ n, (P16918971125429532620.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P7061425439210219310

`∑[2^(n-C(row(n)+1, 2))]`
-/

namespace A288349.P7061425439210219310
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P7061425439210219310

namespace A288349

/-- `∑[2^(n-C(row(n)+1, 2))]` -/
def P7061425439210219310.Spec : Prop :=
  ∀ n, P7061425439210219310.a n = (A288349 (n + 1) : ℚ)

end A288349

/-! ## A288349.P13340406201753723170

`∑[2^(n-C(round(sqrt(2*(n+1))), 2))]`
-/

namespace A288349.P13340406201753723170
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat 2 : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P13340406201753723170

namespace A288349

/-- `∑[2^(n-C(round(sqrt(2*(n+1))), 2))]` -/
def P13340406201753723170.Spec : Prop :=
  ∀ n, P13340406201753723170.a n = (A288349 (n + 1) : ℚ)

end A288349

/-! ## A288349.P5593532666012884334

`∑[(2*a(n-1))^(1-char[∑[n]])]` with `a(0)=1`
-/

namespace A288349.P5593532666012884334
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (2 * f1 (n - 1)) ^ (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P5593532666012884334

namespace A288349

/-- `∑[(2*a(n-1))^(1-char[∑[n]])]` -/
def P5593532666012884334.Spec : Prop :=
  ∀ n, P5593532666012884334.a n = (A288349 (n + 1) : ℚ)

end A288349

/-! ## A288349.P12437596968528376136

`∑[T(n-1,k)+(1-T(n-1,k))*(2*T(n,k-1)-T(n-1,k))]` with `a(0)=1, a(1)=1`
-/

namespace A288349.P12437596968528376136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n + (1 - SequenceMachineLib.triUp f1 n) * (2 * SequenceMachineLib.triLeft f1 n - SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P12437596968528376136

namespace A288349

/-- `∑[T(n-1,k)+(1-T(n-1,k))*(2*T(n,k-1)-T(n-1,k))]` -/
def P12437596968528376136.Spec : Prop :=
  ∀ n, P12437596968528376136.a n = A288349 (n + 1)

end A288349

/-! ## A288349.P2654528822955700226

`∑[A059268(n)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288349

/-- `∑[A059268(n)]` -/
def P2654528822955700226.Spec : Prop :=
  ∀ n, P2654528822955700226.a n = A288349 (n + 1)

theorem P2654528822955700226.correct : P2654528822955700226.Spec := by
  intro n
  simp only [A288349, Nat.add_sub_cancel]

end A288349

/-! ## A288349.P13863416125460851944

`∑[A000079(col(n))]`
-/

namespace A288349.P13863416125460851944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P13863416125460851944

namespace A288349

/-- `∑[A000079(col(n))]` -/
def P13863416125460851944.Spec : Prop :=
  ∀ n, P13863416125460851944.a n = A288349 (n + 1)

end A288349

/-! ## A288349.P1706678802914130753

`∑[2^A002262(n)]`
-/

namespace A288349.P1706678802914130753
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P1706678802914130753

namespace A288349

/-- `∑[2^A002262(n)]` -/
def P1706678802914130753.Spec : Prop :=
  ∀ n, P1706678802914130753.a n = (A288349 (n + 1) : ℚ)

end A288349

/-! ## A288349.P3011876303129793766

`∑[2^(A002260(n+1)-1)]`
-/

namespace A288349.P3011876303129793766
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002260 (n + 1) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P3011876303129793766

namespace A288349

/-- `∑[2^(A002260(n+1)-1)]` -/
def P3011876303129793766.Spec : Prop :=
  ∀ n, P3011876303129793766.a n = (A288349 (n + 1) : ℚ)

end A288349

/-! ## A288349.P12721864655227374637

`∑[gcd(2*a(n-1), A010816(n))]` with `a(0)=1`
-/

namespace A288349.P12721864655227374637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.gcd (2 * f1 (n - 1) : ℤ) (A010816 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P12721864655227374637

namespace A288349

/-- `∑[gcd(2*a(n-1), A010816(n))]` -/
def P12721864655227374637.Spec : Prop :=
  ∀ n, (P12721864655227374637.a n : ℤ) = A288349 (n + 1)

end A288349

/-! ## A288349.P10299548857923004452

`∑[A000079(A002262(n))]`
-/

namespace A288349.P10299548857923004452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288349.P10299548857923004452

namespace A288349

/-- `∑[A000079(A002262(n))]` -/
def P10299548857923004452.Spec : Prop :=
  ∀ n, P10299548857923004452.a n = A288349 (n + 1)

end A288349

/-!
# A288352: Number of strings of n digits from 1..9 such that a formula using the single digits in the given order with result 0 needs at least one division.

The programs for A288352, there is no canonical definition to state claims against.
-/

/-! ## A288352.P1436697704329779414

`A246441(C(∑[A336852(n+1)], n))`
-/

namespace A288352.P1436697704329779414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336852 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246441 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat n)

end

end A288352.P1436697704329779414

/-!
# A288353: Strings of 3 digits from 1...9, such that no formula using the single digits in the given order exists that evaluates to 0.

The programs for A288353, there is no canonical definition to state claims against.
-/

/-! ## A288353.P15221766583867818665

`A080537(A185053(n))+n`
-/

namespace A288353.P15221766583867818665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080537 (A185053 n).toNat + (n : ℤ)

end

end A288353.P15221766583867818665

/-! ## A288353.P5496565109960933297

`or(A098238(n), A261920(A083826(n+1)))`
-/

namespace A288353.P5496565109960933297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A098238 n) (A261920 (A083826 (n + 1)).toNat)

end

end A288353.P5496565109960933297

/-! ## A288353.P13464275209143905173

`or(A108611(n), A261920(A083826(n+1)))`
-/

namespace A288353.P13464275209143905173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A108611 n) (A261920 (A083826 (n + 1)).toNat)

end

end A288353.P13464275209143905173

/-! ## A288353.P2664647230972684920

`or(A185053(n), A261920(A083826(n+1)))`
-/

namespace A288353.P2664647230972684920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A185053 n) (A261920 (A083826 (n + 1)).toNat)

end

end A288353.P2664647230972684920

/-!
# A288361: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 451", based on the 5-celled von Neumann neighborhood.

The programs for A288361, there is no canonical definition to state claims against.
-/

/-! ## A288361.P32331905589013796

`A286638(n)+A010051(A000079(n))`
-/

namespace A288361.P32331905589013796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286638 n + A010051 (A000079 n).toNat

end

end A288361.P32331905589013796

/-! ## A288361.P2717939003455529340

`A286638(n)+A010051(A003945(n))`
-/

namespace A288361.P2717939003455529340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286638 n + A010051 (A003945 n).toNat

end

end A288361.P2717939003455529340

/-! ## A288361.P16350290667640138237

`A286638(n)+A000007(A033305(n))`
-/

namespace A288361.P16350290667640138237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286638 n + A000007 (A033305 n).toNat

end

end A288361.P16350290667640138237

/-! ## A288361.P1048305356966727910

`A286638(n)+A036987(A000051(n))`
-/

namespace A288361.P1048305356966727910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286638 n + A036987 (A000051 n).toNat

end

end A288361.P1048305356966727910

/-! ## A288361.P8107218509153858854

`A286638(A063667(A080012(n))+n)`
-/

namespace A288361.P8107218509153858854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286638 (A063667 (A080012 n).toNat + (n : ℤ)).toNat

end

end A288361.P8107218509153858854

/-!
# A288362: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 451", based on the 5-celled von Neumann neighborhood.

The programs for A288362, there is no canonical definition to state claims against.
-/

/-! ## A288362.P676606022373657286

`A007088(A288364(n))`
-/

namespace A288362.P676606022373657286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288364 n).toNat

end

end A288362.P676606022373657286

/-!
# A288363: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 451", based on the 5-celled von Neumann neighborhood.

The programs for A288363, there is no canonical definition to state claims against.
-/

/-! ## A288363.P16992340879000367235

`A288359(n)+A010051(2^n)`
-/

namespace A288363.P16992340879000367235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288359 n + A010051 (2 ^ n)

end

end A288363.P16992340879000367235

/-! ## A288363.P10213168681390696920

`A130481(A286640(n))`
-/

namespace A288363.P10213168681390696920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130481 (A286640 n).toNat

end

end A288363.P10213168681390696920

/-!
# A288364: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 451", based on the 5-celled von Neumann neighborhood.

The programs for A288364, there is no canonical definition to state claims against.
-/

/-! ## A288364.P720385546125982578

`lcm(A006530(A288363(n)), A286641(n))`
-/

namespace A288364.P720385546125982578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006530 (A288363 n).toNat) (A286641 n)

end

end A288364.P720385546125982578

/-! ## A288364.P9587394088122647773

`lcm(A020639(A286644(n)), A288360(n))`
-/

namespace A288364.P9587394088122647773
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020639 (A286644 n).toNat) (A288360 n)

end

end A288364.P9587394088122647773

/-! ## A288364.P3894441965282498519

`A288360(or(n, A063667(A005220(n))))`
-/

namespace A288364.P3894441965282498519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288360 (Int.lor (n : ℤ) (A063667 (A005220 n).toNat)).toNat

end

end A288364.P3894441965282498519

/-! ## A288364.P18098301749447149673

`or(A127802(A001891(n)), A288360(n))`
-/

namespace A288364.P18098301749447149673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A127802 (A001891 n).toNat) (A288360 n)

end

end A288364.P18098301749447149673

/-! ## A288364.P11582354446825381862

`A286641(or(n, A063667(A080012(n))))`
-/

namespace A288364.P11582354446825381862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286641 (Int.lor (n : ℤ) (A063667 (A080012 n).toNat)).toNat

end

end A288364.P11582354446825381862

/-!
# A288365: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 453", based on the 5-celled von Neumann neighborhood.

The programs for A288365, there is no canonical definition to state claims against.
-/

/-! ## A288365.P12159724870351229778

`A007088(A288367(n))`
-/

namespace A288365.P12159724870351229778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288367 n).toNat

end

end A288365.P12159724870351229778

/-! ## A288365.P4838911978224179180

`A185544(2*A288367(n))`
-/

namespace A288365.P4838911978224179180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288367 n).toNat

end

end A288365.P4838911978224179180

/-! ## A288365.P2329955485825254516

`A281848(n)^A303138(A006882(n))`
-/

namespace A288365.P2329955485825254516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A281848 n : ℚ) ^ (A303138 (A006882 n).toNat : ℤ)

end

end A288365.P2329955485825254516

/-! ## A288365.P11609785891781439652

`gcd(A007949(A289066(n)), A282214(n))`
-/

namespace A288365.P11609785891781439652
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007949 (A289066 n).toNat) (A282214 n)

end

end A288365.P11609785891781439652

/-!
# A288366: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 453", based on the 5-celled von Neumann neighborhood.

The programs for A288366, there is no canonical definition to state claims against.
-/

/-! ## A288366.P15991919168907734512

`A007088(A288368(n))`
-/

namespace A288366.P15991919168907734512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288368 n).toNat

end

end A288366.P15991919168907734512

/-! ## A288366.P8189137071108332279

`A185544(2*A288368(n))`
-/

namespace A288366.P8189137071108332279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288368 n).toNat

end

end A288366.P8189137071108332279

/-!
# A288367: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 453", based on the 5-celled von Neumann neighborhood.

The programs for A288367, there is no canonical definition to state claims against.
-/

/-! ## A288367.P8637844937238620825

`A287977(n)+A184955(2*n+1)`
-/

namespace A288367.P8637844937238620825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287977 n + A184955 (2 * n + 1)

end

end A288367.P8637844937238620825

/-! ## A288367.P8406596640572754643

`A282216(A004891(n+1))^(n%2)`
-/

namespace A288367.P8406596640572754643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282216 (A004891 (n + 1)).toNat ^ (n % 2)

end

end A288367.P8406596640572754643

/-! ## A288367.P17871156794991672361

`A282216(n)^A303138(A006882(n))`
-/

namespace A288367.P17871156794991672361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282216 n : ℚ) ^ (A303138 (A006882 n).toNat : ℤ)

end

end A288367.P17871156794991672361

/-! ## A288367.P5181527911934002425

`gcd(A007949(A289066(n)), A282216(n))`
-/

namespace A288367.P5181527911934002425
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007949 (A289066 n).toNat) (A282216 n)

end

end A288367.P5181527911934002425

/-!
# A288368: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 453", based on the 5-celled von Neumann neighborhood.

The programs for A288368, there is no canonical definition to state claims against.
-/

/-! ## A288368.P14106906078664818366

`A287978(n)+A061858(A181545(n))`
-/

namespace A288368.P14106906078664818366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287978 n + A061858 (A181545 n).toNat

end

end A288368.P14106906078664818366

/-! ## A288368.P11960284286898905261

`A287978(n)+A061858(A005646(n+1))`
-/

namespace A288368.P11960284286898905261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287978 n + A061858 (A005646 (n + 1)).toNat

end

end A288368.P11960284286898905261

/-! ## A288368.P5090077878496874154

`or(A180662(A224867(3*n+4)), A287978(n))`
-/

namespace A288368.P5090077878496874154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A180662 (A224867 (3 * n + 4)).toNat) (A287978 n)

end

end A288368.P5090077878496874154

/-!
# A288369: Primes of the form k!10 + 1, where k!10 is the decuple factorial number (A288327).

The programs for A288369, there is no canonical definition to state claims against.
-/

/-! ## A288369.P18421988787454296682

`1+A288327(A204656(n+2))`
-/

namespace A288369.P18421988787454296682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A288327 (A204656 (n + 2)).toNat

end

end A288369.P18421988787454296682

/-! ## A288369.P14363931419530821402

`p?[A288327(n+1)+1]`
-/

namespace A288369.P14363931419530821402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288327 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288369.P14363931419530821402

/-! ## A288369.P3419383876285455548

`record[A020639(A288327(n)+1)]`
-/

namespace A288369.P3419383876285455548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A288327 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288369.P3419383876285455548

/-!
# A288370: Primes of the form k!10 + 2, where k!10 is the decuple factorial number (A288327).

The programs for A288370, there is no canonical definition to state claims against.
-/

/-! ## A288370.P4017403038607267357

`2+A288327(A204657(n+2))`
-/

namespace A288370.P4017403038607267357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A288327 (A204657 (n + 2)).toNat

end

end A288370.P4017403038607267357

/-! ## A288370.P1029942613200302614

`p?[A288327(n+1)+2]`
-/

namespace A288370.P1029942613200302614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288327 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288370.P1029942613200302614

/-! ## A288370.P11372718283479337320

`record[A014963(A288327(n)+2)]`
-/

namespace A288370.P11372718283479337320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A288327 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288370.P11372718283479337320

/-! ## A288370.P6813862195822560343

`record[A020639(A288327(n)+2)]`
-/

namespace A288370.P6813862195822560343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A288327 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288370.P6813862195822560343

/-! ## A288370.P5217132962122473251

`p?[A325273(n)+A288327(n)]`
-/

namespace A288370.P5217132962122473251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325273 n + A288327 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288370.P5217132962122473251

/-!
# A288371: Primes of the form k!9 + 1, where k!9 is the nonuple factorial number (A114806).

The programs for A288371, there is no canonical definition to state claims against.
-/

/-! ## A288371.P6003008320305478093

`1+A114806(A204660(n+2))`
-/

namespace A288371.P6003008320305478093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A114806 (A204660 (n + 2)).toNat

end

end A288371.P6003008320305478093

/-! ## A288371.P9006132092068151266

`p?[A114806(n+1)+1]`
-/

namespace A288371.P9006132092068151266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288371.P9006132092068151266

/-! ## A288371.P2115305267181328642

`record[A006530((A114806(n)+1)*(n+1))]`
-/

namespace A288371.P2115305267181328642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((A114806 n + 1) * (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288371.P2115305267181328642

/-! ## A288371.P6782360469244055363

`A123318(A052383(a(n-1)))` with `a(0)=2`
-/

namespace A288371.P6782360469244055363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A123318 (A052383 (a (n - 1)).toNat).toNat

end

end A288371.P6782360469244055363

/-! ## A288371.P13888456564550976963

`A042988(lt[A085215(2*n+1), 9])`
-/

namespace A288371.P13888456564550976963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085215 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042988 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A288371.P13888456564550976963

/-!
# A288372: Fixed point of the mapping 00->0001, 1->01, starting with 00.

The programs for A288372, there is no canonical definition to state claims against.
-/

/-! ## A288372.P15623535020910034051

`Δ[fp[A288374(n+1)]]`
-/

namespace A288372.P15623535020910034051
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288374 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288372.P15623535020910034051

/-! ## A288372.P4274257319855619709

`char[A288374(1+n)-1]`
-/

namespace A288372.P4274257319855619709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288374 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288372.P4274257319855619709

/-! ## A288372.P14573712013980207897

`char[A287380(2+n)-2]`
-/

namespace A288372.P14573712013980207897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287380 (2 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288372.P14573712013980207897

/-! ## A288372.P16972019480928837865

`1-char[A288373(1+n)-1]`
-/

namespace A288372.P16972019480928837865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288373 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288372.P16972019480928837865

/-! ## A288372.P257991080070294587

`char[A287003(n+1)-2+n]`
-/

namespace A288372.P257991080070294587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287003 (n + 1) - 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288372.P257991080070294587

/-! ## A288372.P6775778795609508975

`A287931(n+2)-char[1]`
-/

namespace A288372.P6775778795609508975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 2) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A288372.P6775778795609508975

/-! ## A288372.P17198699194362843635

`A287931(n+1-floor(Δ[9/(n+1)]))`
-/

namespace A288372.P17198699194362843635
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  9 / (n + 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 ((n + 1 : ℤ) - ⌊f1 (n + 1) - f1 n⌋).toNat

end

end A288372.P17198699194362843635

/-! ## A288372.P14708657681596341566

`A267936(n+1)*A287931(n+2)`
-/

namespace A288372.P14708657681596341566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267936 (n + 1) * A287931 (n + 2)

end

end A288372.P14708657681596341566

/-! ## A288372.P4493311205466336387

`A171905(n+2)*A287931(n+2)`
-/

namespace A288372.P4493311205466336387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171905 (n + 2) * A287931 (n + 2)

end

end A288372.P4493311205466336387

/-! ## A288372.P1264553087015108939

`char[A288373(n+2)]*A287931(n+2)`
-/

namespace A288372.P1264553087015108939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288373 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A287931 (n + 2)

end

end A288372.P1264553087015108939

/-! ## A288372.P17772932627775065155

`(2-A309059(n+2))*A287931(n+2)`
-/

namespace A288372.P17772932627775065155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A309059 (n + 2)) * A287931 (n + 2)

end

end A288372.P17772932627775065155

/-!
# A288373: Positions of 0 in A288372; complement of A288316.

The programs for A288373, there is no canonical definition to state claims against.
-/

/-! ## A288373.P17937850745328384037

`comp[A288374(1+n)-1]+1`
-/

namespace A288373.P17937850745328384037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288374 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288373.P17937850745328384037

/-! ## A288373.P2956651860385360888

`comp[A287380(n+2)-2]+1`
-/

namespace A288373.P2956651860385360888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287380 (n + 2) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288373.P2956651860385360888

/-! ## A288373.P10523788023549027282

`comp[A287003(1+n)-1+n]`
-/

namespace A288373.P10523788023549027282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287003 (1 + n) - 1 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288373.P10523788023549027282

/-! ## A288373.P5446686431128434349

`∑[char[eq[0, A287002(n+1)]]]+n`
-/

namespace A288373.P5446686431128434349
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287002 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A288373.P5446686431128434349

/-! ## A288373.P4443761363220052346

`A287379(n+1)-A157928(n)`
-/

namespace A288373.P4443761363220052346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287379 (n + 1) - A157928 n

end

end A288373.P4443761363220052346

/-! ## A288373.P12066336400436953347

`eq[0, A288372(n+1)]+1`
-/

namespace A288373.P12066336400436953347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288372 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288373.P12066336400436953347

/-! ## A288373.P16043516905798952924

`a(n-1)+A288372(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A288373.P16043516905798952924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A288372 (a (n - 1) + 1).toNat + 1)

end

end A288373.P16043516905798952924

/-! ## A288373.P16406661864942346299

`eq[A154272(n+1), A287931(n+1)]`
-/

namespace A288373.P16406661864942346299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288373.P16406661864942346299

/-!
# A288374: Positions of 1 in A288372; complement of A288316.

The programs for A288374, there is no canonical definition to state claims against.
-/

/-! ## A288374.P12712398232125628044

`A287380(2+n)-1`
-/

namespace A288374.P12712398232125628044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287380 (2 + n) - 1

end

end A288374.P12712398232125628044

/-! ## A288374.P11169716337515596531

`A287003(2+n)+n`
-/

namespace A288374.P11169716337515596531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287003 (2 + n) + (n : ℤ)

end

end A288374.P11169716337515596531

/-! ## A288374.P2239106589063255012

`comp[A288373(n+1)-1]+1`
-/

namespace A288374.P2239106589063255012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288373 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288374.P2239106589063255012

/-! ## A288374.P15573438392622414301

`eq[1, A288372(n+1)]+1`
-/

namespace A288374.P15573438392622414301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288372 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288374.P15573438392622414301

/-! ## A288374.P3545902831952478454

`lt[2, n*A287931(n+1)]`
-/

namespace A288374.P3545902831952478454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A287931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288374.P3545902831952478454

/-! ## A288374.P10886230485099188778

`A023443(A287380(n+2))`
-/

namespace A288374.P10886230485099188778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A287380 (n + 2)).toNat

end

end A288374.P10886230485099188778

/-! ## A288374.P17717578186928062998

`filter[A116966(n), A288372(#)]`
-/

namespace A288374.P17717578186928062998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288372 (f1 j).toNat = 1) n)

end

end A288374.P17717578186928062998

/-! ## A288374.P17230677993561192378

`filter[A344180(n), A288372(#)]`
-/

namespace A288374.P17230677993561192378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288372 (f1 j).toNat = 1) n)

end

end A288374.P17230677993561192378

/-! ## A288374.P11184418886527128710

`filter[A014681(n+1), A288372(#)]`
-/

namespace A288374.P11184418886527128710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288372 (f1 j).toNat = 1) n)

end

end A288374.P11184418886527128710

/-! ## A288374.P5722549609603804724

`filter[A063992(n+1), A288372(#)]`
-/

namespace A288374.P5722549609603804724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288372 (f1 j).toNat = 1) n)

end

end A288374.P5722549609603804724

/-! ## A288374.P10849001198341636615

`filter[A064429(n+1), A288372(#)]`
-/

namespace A288374.P10849001198341636615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288372 (f1 j).toNat = 1) n)

end

end A288374.P10849001198341636615

/-! ## A288374.P569172656761718841

`filter[A065190(n+1), A288372(#)]`
-/

namespace A288374.P569172656761718841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288372 (f1 j).toNat = 1) n)

end

end A288374.P569172656761718841

/-! ## A288374.P4945145757290221729

`eq[A261143(n), A287931(n+1)]`
-/

namespace A288374.P4945145757290221729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288374.P4945145757290221729

/-! ## A288374.P7202463457735818470

`eq[1, A287931(A267936(n)+n)]`
-/

namespace A288374.P7202463457735818470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (A267936 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288374.P7202463457735818470

/-! ## A288374.P7207037909932611454

`eq[1, A287931(A329684(n)+n)]`
-/

namespace A288374.P7207037909932611454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (A329684 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288374.P7207037909932611454

/-! ## A288374.P1359813768942650899

`eq[A171624(n+1), A287931(n+1)]`
-/

namespace A288374.P1359813768942650899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288374.P1359813768942650899

/-! ## A288374.P17867348746028399475

`eq[A171905(n+1), A287931(n+1)]`
-/

namespace A288374.P17867348746028399475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288374.P17867348746028399475

/-! ## A288374.P14197933073239330781

`eq[A287931(n+1), A309059(n+1)]`
-/

namespace A288374.P14197933073239330781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309059 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288374.P14197933073239330781

/-! ## A288374.P8011115665664386018

`eq[A287931(n+1), A358691(n+1)]`
-/

namespace A288374.P8011115665664386018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358691 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288374.P8011115665664386018

/-! ## A288374.P2959768236841200915

`lt[char[A288373(n+1)], A287931(n+1)]`
-/

namespace A288374.P2959768236841200915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288373 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A288374.P2959768236841200915

/-!
# A288375: Fixed point of the mapping 00->1000, 10->1001, starting at 00.

The programs for A288375, the canonical program `A288375.P11198343109749476513` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288375 has offset 1).

The definition of A288375 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288375.P10970870831639959363

`Δ[fp[A283794(n+1)]]`
-/

namespace A288375.P10970870831639959363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283794 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288375.P10970870831639959363

namespace A288375

/-- `Δ[fp[A283794(n+1)]]` -/
def P10970870831639959363.Spec : Prop :=
  ∀ n, P10970870831639959363.a n = A288375 (n + 1)

end A288375

/-! ## A288375.P14474663757256406198

`char[A283794(1+n)-1]`
-/

namespace A288375.P14474663757256406198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283794 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288375.P14474663757256406198

namespace A288375

/-- `char[A283794(1+n)-1]` -/
def P14474663757256406198.Spec : Prop :=
  ∀ n, (P14474663757256406198.a n : ℤ) = A288375 (n + 1)

end A288375

/-! ## A288375.P6350105517393569983

`char[A288602(1+n)-2]`
-/

namespace A288375.P6350105517393569983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288602 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288375.P6350105517393569983

namespace A288375

/-- `char[A288602(1+n)-2]` -/
def P6350105517393569983.Spec : Prop :=
  ∀ n, (P6350105517393569983.a n : ℤ) = A288375 (n + 1)

end A288375

/-! ## A288375.P14565457791044800109

`char[comp[A288625(1+n)-1]]`
-/

namespace A288375.P14565457791044800109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288625 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288375.P14565457791044800109

namespace A288375

/-- `char[comp[A288625(1+n)-1]]` -/
def P14565457791044800109.Spec : Prop :=
  ∀ n, (P14565457791044800109.a n : ℤ) = A288375 (n + 1)

end A288375

/-! ## A288375.P4251098903099170652

`char[comp[A288601(n+1)-2]]`
-/

namespace A288375.P4251098903099170652
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288601 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288375.P4251098903099170652

namespace A288375

/-- `char[comp[A288601(n+1)-2]]` -/
def P4251098903099170652.Spec : Prop :=
  ∀ n, (P4251098903099170652.a n : ℤ) = A288375 (n + 1)

end A288375

/-! ## A288375.P11198343109749476513

`1-char[A219641(n)+1+n]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288375

/-- `1-char[A219641(n)+1+n]` -/
def P11198343109749476513.Spec : Prop :=
  ∀ n, P11198343109749476513.a n = A288375 (n + 1)

theorem P11198343109749476513.correct : P11198343109749476513.Spec := by
  intro n
  simp only [A288375, Nat.add_sub_cancel]

end A288375

/-! ## A288375.P3760596803745944295

`char[A288931(2*n+1)-(n+1)]`
-/

namespace A288375.P3760596803745944295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (2 * n + 1) - (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288375.P3760596803745944295

namespace A288375

/-- `char[A288931(2*n+1)-(n+1)]` -/
def P3760596803745944295.Spec : Prop :=
  ∀ n, (P3760596803745944295.a n : ℤ) = A288375 (n + 1)

end A288375

/-! ## A288375.P343762759455675204

`A001221(Δ[comp[A288931(2*n+1)]])`
-/

namespace A288375.P343762759455675204
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288375.P343762759455675204

namespace A288375

/-- `A001221(Δ[comp[A288931(2*n+1)]])` -/
def P343762759455675204.Spec : Prop :=
  ∀ n, P343762759455675204.a n = A288375 (n + 1)

end A288375

/-! ## A288375.P13120477885503659026

`A001222(Δ[comp[A288931(2*n+1)]])`
-/

namespace A288375.P13120477885503659026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288375.P13120477885503659026

namespace A288375

/-- `A001222(Δ[comp[A288931(2*n+1)]])` -/
def P13120477885503659026.Spec : Prop :=
  ∀ n, P13120477885503659026.a n = A288375 (n + 1)

end A288375

/-! ## A288375.P6355610819460510268

`A288600(2+n)`
-/

namespace A288375.P6355610819460510268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (2 + n)

end

end A288375.P6355610819460510268

namespace A288375

/-- `A288600(2+n)` -/
def P6355610819460510268.Spec : Prop :=
  ∀ n, P6355610819460510268.a n = A288375 (n + 1)

end A288375

/-!
# A288376: Primes of the form k!2+2, where k!2 is the double factorial number (A006852).

The programs for A288376, there is no canonical definition to state claims against.
-/

/-! ## A288376.P2417696831989375269

`A006882(A076185(n+2))+2`
-/

namespace A288376.P2417696831989375269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (A076185 (n + 2)).toNat + 2

end

end A288376.P2417696831989375269

/-! ## A288376.P1279605602669793261

`record[xor(2-A103512(n+1), A103511(n+1))]`
-/

namespace A288376.P1279605602669793261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 - A103512 (n + 1)) (A103511 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288376.P1279605602669793261

/-!
# A288377: Fixed point of the mapping 00->0001, 1->10, starting with 00.

The programs for A288377, there is no canonical definition to state claims against.
-/

/-! ## A288377.P6557934874136745324

`Δ[fp[A288379(n+1)]]`
-/

namespace A288377.P6557934874136745324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288379 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288377.P6557934874136745324

/-! ## A288377.P927752703309499237

`char[A288379(1+n)-1]`
-/

namespace A288377.P927752703309499237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288379 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288377.P927752703309499237

/-! ## A288377.P9528012966524010305

`char[comp[A288378(1+n)-1]]`
-/

namespace A288377.P9528012966524010305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288378 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288377.P9528012966524010305

/-! ## A288377.P16625110190915305661

`char[abs(A288379(A028310(n))-1)]`
-/

namespace A288377.P16625110190915305661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288379 (A028310 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288377.P16625110190915305661

/-! ## A288377.P4020145701135375517

`char[record[A288379(A133310(n))-1]]`
-/

namespace A288377.P4020145701135375517
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288379 (A133310 n).toNat - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288377.P4020145701135375517

/-! ## A288377.P16263858928787801899

`char[record[A288379(A152271(n))-1]]`
-/

namespace A288377.P16263858928787801899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288379 (A152271 n).toNat - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288377.P16263858928787801899

/-!
# A288378: Positions of 0 in A288377; complement of A288379.

The programs for A288378, there is no canonical definition to state claims against.
-/

/-! ## A288378.P11827896245585180415

`comp[A288379(n+1)-1]+1`
-/

namespace A288378.P11827896245585180415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288379 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288378.P11827896245585180415

/-! ## A288378.P15088859700959869254

`eq[0, A288377(1+n)]+1`
-/

namespace A288378.P15088859700959869254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288378.P15088859700959869254

/-! ## A288378.P17245465482670987341

`lt[A288377(n+1), 1]+1`
-/

namespace A288378.P17245465482670987341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288378.P17245465482670987341

/-! ## A288378.P15807018456657610552

`record[n+1-A034262(n)*A288377(n+1)]`
-/

namespace A288378.P15807018456657610552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A034262 n * A288377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P15807018456657610552

/-! ## A288378.P6404513263549432617

`record[n+1-A074378(n)*A288377(n+1)]`
-/

namespace A288378.P6404513263549432617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A074378 n * A288377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P6404513263549432617

/-! ## A288378.P8089630191943046902

`record[n+1-A259110(n)*A288377(n+1)]`
-/

namespace A288378.P8089630191943046902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A259110 n * A288377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P8089630191943046902

/-! ## A288378.P509240427430466970

`record[n+1-A243503(n+1)*A288377(n+1)]`
-/

namespace A288378.P509240427430466970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A243503 (n + 1) * A288377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P509240427430466970

/-! ## A288378.P8221550203594656030

`record[n+1-A288377(n+1)*A288379(n+1)]`
-/

namespace A288378.P8221550203594656030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288377 (n + 1) * A288379 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P8221550203594656030

/-! ## A288378.P15462280513459734949

`eq[A028310(n)-n, A288377(A028310(n))]`
-/

namespace A288378.P15462280513459734949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288378.P15462280513459734949

/-! ## A288378.P12036105172541994139

`record[n+1-A261222(n)*A288377(n+1)]`
-/

namespace A288378.P12036105172541994139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A261222 n * A288377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P12036105172541994139

/-! ## A288378.P6227703027106401336

`record[and(n+1, A299912(n*A288377(n+1)+1))]`
-/

namespace A288378.P6227703027106401336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A299912 ((n : ℤ) * A288377 (n + 1) + 1).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P6227703027106401336

/-! ## A288378.P6390934067212655549

`comp[A000027(n+1)*A288377(n+1)]`
-/

namespace A288378.P6390934067212655549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A288377 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288378.P6390934067212655549

/-! ## A288378.P11984473369490711258

`record[n+1-A288377(n+1)*A288380(n)]`
-/

namespace A288378.P11984473369490711258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288377 (n + 1) * A288380 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288378.P11984473369490711258

/-!
# A288379: Positions of 1 in A288377; complement of A288378.

The programs for A288379, there is no canonical definition to state claims against.
-/

/-! ## A288379.P15274114943822975884

`comp[A288378(1+n)-1]+1`
-/

namespace A288379.P15274114943822975884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288378 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288379.P15274114943822975884

/-! ## A288379.P13940109339955987725

`eq[1, A288377(1+n)]+1`
-/

namespace A288379.P13940109339955987725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288379.P13940109339955987725

/-! ## A288379.P17026017851977232228

`lt[0, A288377(A028310(n))]`
-/

namespace A288379.P17026017851977232228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288379.P17026017851977232228

/-! ## A288379.P7741361691166985418

`filter[A344180(n), A288377(#)]`
-/

namespace A288379.P7741361691166985418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P7741361691166985418

/-! ## A288379.P1173168746497132183

`A020725(eq[1, A288377(n+1)])`
-/

namespace A288379.P1173168746497132183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288379.P1173168746497132183

/-! ## A288379.P17102953410531560321

`filter[A133398(n+1), A288377(#)]`
-/

namespace A288379.P17102953410531560321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133398 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P17102953410531560321

/-! ## A288379.P3036133962199100384

`filter[A138836(n+1), A288377(#)]`
-/

namespace A288379.P3036133962199100384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P3036133962199100384

/-! ## A288379.P14044648243417359874

`eq[1, A288377(A000007(n)+n)]`
-/

namespace A288379.P14044648243417359874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288379.P14044648243417359874

/-! ## A288379.P4911266850702133778

`eq[1, A288377(A130706(n)+n)]`
-/

namespace A288379.P4911266850702133778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (A130706 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288379.P4911266850702133778

/-! ## A288379.P2022192857581471984

`filter[A092942(n+1), A288377(#)]`
-/

namespace A288379.P2022192857581471984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P2022192857581471984

/-! ## A288379.P12480223056399226482

`filter[A019303(n), A288377(#)]`
-/

namespace A288379.P12480223056399226482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P12480223056399226482

/-! ## A288379.P8048027936745308296

`filter[A282738(n), A288377(#)]`
-/

namespace A288379.P8048027936745308296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P8048027936745308296

/-! ## A288379.P7168345236016362543

`filter[A133622(n+1), A288377(#)]`
-/

namespace A288379.P7168345236016362543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P7168345236016362543

/-! ## A288379.P15264789560470928403

`filter[A179820(n+1), A288377(#)]`
-/

namespace A288379.P15264789560470928403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179820 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P15264789560470928403

/-! ## A288379.P12644080648542297212

`filter[A152271(n), A288377(#)]`
-/

namespace A288379.P12644080648542297212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P12644080648542297212

/-! ## A288379.P3164746573721610290

`filter[A158416(n), A288377(#)]`
-/

namespace A288379.P3164746573721610290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P3164746573721610290

/-! ## A288379.P11381583249182168094

`eq[1, A288377(A065033(2*n))]`
-/

namespace A288379.P11381583249182168094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288379.P11381583249182168094

/-! ## A288379.P7816682220064116897

`eq[1, A288377(A123108(2*n))]`
-/

namespace A288379.P7816682220064116897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288377 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288379.P7816682220064116897

/-! ## A288379.P16004835372433953513

`filter[A038459(n+1), A288377(#)]`
-/

namespace A288379.P16004835372433953513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288377 (f1 j).toNat = 1) n)

end

end A288379.P16004835372433953513

/-! ## A288379.P7532293543195110265

`eq[char[A288378(n+1)], A288352(3*n+4)]`
-/

namespace A288379.P7532293543195110265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288378 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288352 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288379.P7532293543195110265

/-!
# A288380: a(n) = 3*a(n-1) - 3*a(n-2) + 3*a(n-3) - 3*a(n-4) + a(n-5) for n >= 1, where a(0) = 2, a(1) = 4, a(2) = 7. a(3) = 11, a(4) = 20.

The programs for A288380, the canonical program `A288380.P11868395335621616048` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288380 has offset 0).

The definition of A288380 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-3*a(n-2)+3*a(n-3)-3*a(n-4)+a(n-5)` (program `A288380.P11868395335621616048`, by `A288380.P11868395335621616048.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288380.P11833623392820486058

`ogf((2-2x+x^2-4x^3+2x^4)/(1-3x+3x^2-3x^3+3x^4-x^5))`
-/

namespace A288380.P11833623392820486058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, 1, -4, 2] [1, -3, 3, -3, 3, -1] n

end

end A288380.P11833623392820486058

namespace A288380

/-- `ogf((2-2x+x^2-4x^3+2x^4)/(1-3x+3x^2-3x^3+3x^4-x^5))` -/
def P11833623392820486058.Spec : Prop :=
  ∀ n, P11833623392820486058.a n = A288380 n

/-- Found by the tactic `generating_function`. -/
theorem P11833623392820486058.correct : P11833623392820486058.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288380, Nat.add_sub_cancel, A288380.P11833623392820486058.a, A288380.P11868395335621616048.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288380

/-! ## A288380.P11868395335621616048

`3*a(n-1)-3*a(n-2)+3*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=2, a(1)=4, a(2)=7, a(3)=11, a(4)=20`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288380

/-- `3*a(n-1)-3*a(n-2)+3*a(n-3)-3*a(n-4)+a(n-5)` -/
def P11868395335621616048.Spec : Prop :=
  ∀ n, P11868395335621616048.a n = A288380 n

theorem P11868395335621616048.correct : P11868395335621616048.Spec := by
  intro n
  simp only [A288380]

end A288380

/-! ## A288380.P14868628902294096494

`A183324(1+n)+1`
-/

namespace A288380.P14868628902294096494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183324 (1 + n) + 1

end

end A288380.P14868628902294096494

namespace A288380

/-- `A183324(1+n)+1` -/
def P14868628902294096494.Spec : Prop :=
  ∀ n, P14868628902294096494.a n = A288380 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14868628902294096494.correct : P14868628902294096494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288380] [A288380.P14868628902294096494.a, A288380.P11868395335621616048.a] [A183324, A183324.P6500009440408032523.a]

end A288380

/-! ## A288380.P9440433574252502040

`A100048(n)+A118870(n)+1`
-/

namespace A288380.P9440433574252502040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100048 n + (A118870 n + 1)

end

end A288380.P9440433574252502040

namespace A288380

/-- `A100048(n)+A118870(n)+1` -/
def P9440433574252502040.Spec : Prop :=
  ∀ n, P9440433574252502040.a n = A288380 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9440433574252502040.correct : P9440433574252502040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288380] [A288380.P9440433574252502040.a, A288380.P11868395335621616048.a] [A100048, A100048.P13956110710116001576.a, A118870, A118870.P5488737142856365502.a]

end A288380

/-! ## A288380.P15894836990300725525

`A112575(n)+A367400(n)+1`
-/

namespace A288380.P15894836990300725525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 n + (A367400 n + 1)

end

end A288380.P15894836990300725525

namespace A288380

/-- `A112575(n)+A367400(n)+1` -/
def P15894836990300725525.Spec : Prop :=
  ∀ n, P15894836990300725525.a n = A288380 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15894836990300725525.correct : P15894836990300725525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288380] [A288380.P15894836990300725525.a, A288380.P11868395335621616048.a] [A112575, A112575.P15248625132262373415.a, A367400, A367400.P12110256212531602540.a]

end A288380

/-! ## A288380.P14856533973349668394

`A033305(n+1)+record[A033305(n)+1]`
-/

namespace A288380.P14856533973349668394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288380.P14856533973349668394

namespace A288380

/-- `A033305(n+1)+record[A033305(n)+1]` -/
def P14856533973349668394.Spec : Prop :=
  ∀ n, P14856533973349668394.a n = A288380 n

end A288380

/-! ## A288380.P6925098474572368139

`A033305(n+1)+A033305(n+2)+1`
-/

namespace A288380.P6925098474572368139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + (A033305 (n + 2) + 1)

end

end A288380.P6925098474572368139

namespace A288380

/-- `A033305(n+1)+A033305(n+2)+1` -/
def P6925098474572368139.Spec : Prop :=
  ∀ n, P6925098474572368139.a n = A288380 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6925098474572368139.correct : P6925098474572368139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288380] [A288380.P6925098474572368139.a, A288380.P11868395335621616048.a] [A033305, A033305.P874355326494320662.a]

end A288380

/-! ## A288380.P9447615992265947448

`A112575(n)+Δ[A118870(n)]+1`
-/

namespace A288380.P9447615992265947448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 n + (f1 (n + 1) - f1 n + 1)

end

end A288380.P9447615992265947448

namespace A288380

/-- `A112575(n)+Δ[A118870(n)]+1` -/
def P9447615992265947448.Spec : Prop :=
  ∀ n, P9447615992265947448.a n = A288380 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9447615992265947448.correct : P9447615992265947448.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288380] [A288380.P9447615992265947448.f1, A288380.P9447615992265947448.a, A288380.P11868395335621616048.a] [A112575, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a]

end A288380

/-! ## A288380.P915850836884390174

`Δ[A112575(n+2)]+1`
-/

namespace A288380.P915850836884390174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A288380.P915850836884390174

namespace A288380

/-- `Δ[A112575(n+2)]+1` -/
def P915850836884390174.Spec : Prop :=
  ∀ n, P915850836884390174.a n = A288380 n

end A288380

/-!
# A288381: Fixed point of the mapping 00->0001, 1->11, starting with 00.

The programs for A288381, the canonical program `A288381.P12069710010268549905` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288381 has offset 1).

The definition of A288381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288381.P10316288732083492131

`char[floor(log2(1+n))+3+n]`
-/

namespace A288381.P10316288732083492131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (1 + n) + 3 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288381.P10316288732083492131

namespace A288381

/-- `char[floor(log2(1+n))+3+n]` -/
def P10316288732083492131.Spec : Prop :=
  ∀ n, (P10316288732083492131.a n : ℤ) = A288381 (n + 1)

end A288381

/-! ## A288381.P5575444315756882562

`Δ[fp[log2(n+2)+n+3]]`
-/

namespace A288381.P5575444315756882562
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (n + 2 : ℝ) + (n + 3 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288381.P5575444315756882562

namespace A288381

/-- `Δ[fp[log2(n+2)+n+3]]` -/
def P5575444315756882562.Spec : Prop :=
  ∀ n, P5575444315756882562.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P12069710010268549905

`A288132(abs(1-n)+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288381

/-- `A288132(abs(1-n)+1)` -/
def P12069710010268549905.Spec : Prop :=
  ∀ n, P12069710010268549905.a n = A288381 (n + 1)

theorem P12069710010268549905.correct : P12069710010268549905.Spec := by
  intro n
  simp only [A288381, Nat.add_sub_cancel]

end A288381

/-! ## A288381.P8923671777622394718

`3%A319956(abs(1-n))`
-/

namespace A288381.P8923671777622394718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (A319956 |1 - (n : ℤ)|.toNat)

end

end A288381.P8923671777622394718

namespace A288381

/-- `3%A319956(abs(1-n))` -/
def P8923671777622394718.Spec : Prop :=
  ∀ n, P8923671777622394718.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P2249037082405438484

`1-char[A288382(n+1)-1]`
-/

namespace A288381.P2249037082405438484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288382 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288381.P2249037082405438484

namespace A288381

/-- `1-char[A288382(n+1)-1]` -/
def P2249037082405438484.Spec : Prop :=
  ∀ n, P2249037082405438484.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P11501771757553570649

`filter[A285097(n), #!]`
-/

namespace A288381.P11501771757553570649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.factorial (f1 j).toNat = 1) n)

end

end A288381.P11501771757553570649

namespace A288381

/-- `filter[A285097(n), #!]` -/
def P11501771757553570649.Spec : Prop :=
  ∀ n, P11501771757553570649.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P14114960102649738317

`A285097(lt[A285097(n), 2])`
-/

namespace A288381.P14114960102649738317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A288381.P14114960102649738317

namespace A288381

/-- `A285097(lt[A285097(n), 2])` -/
def P14114960102649738317.Spec : Prop :=
  ∀ n, P14114960102649738317.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P7646426154501360131

`filter[A285097(n), A205987(#)]`
-/

namespace A288381.P7646426154501360131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A205987 (f1 j).toNat = 1) n)

end

end A288381.P7646426154501360131

namespace A288381

/-- `filter[A285097(n), A205987(#)]` -/
def P7646426154501360131.Spec : Prop :=
  ∀ n, P7646426154501360131.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P10846341269988842804

`filter[A285097(n), A256433(#)]`
-/

namespace A288381.P10846341269988842804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A256433 (f1 j).toNat = 1) n)

end

end A288381.P10846341269988842804

namespace A288381

/-- `filter[A285097(n), A256433(#)]` -/
def P10846341269988842804.Spec : Prop :=
  ∀ n, P10846341269988842804.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P10109334286717343378

`filter[A285097(n), A370118(#)]`
-/

namespace A288381.P10109334286717343378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370118 (f1 j).toNat = 1) n)

end

end A288381.P10109334286717343378

namespace A288381

/-- `filter[A285097(n), A370118(#)]` -/
def P10109334286717343378.Spec : Prop :=
  ∀ n, P10109334286717343378.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P6426158512846674946

`filter[A285097(n), A374016(#)]`
-/

namespace A288381.P6426158512846674946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374016 (f1 j).toNat = 1) n)

end

end A288381.P6426158512846674946

namespace A288381

/-- `filter[A285097(n), A374016(#)]` -/
def P6426158512846674946.Spec : Prop :=
  ∀ n, P6426158512846674946.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P3704774023161532368

`A038189(eq[1, A255738(n+1)+A038189(n)])`
-/

namespace A288381.P3704774023161532368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255738 (n + 1) + A038189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288381.P3704774023161532368

namespace A288381

/-- `A038189(eq[1, A255738(n+1)+A038189(n)])` -/
def P3704774023161532368.Spec : Prop :=
  ∀ n, P3704774023161532368.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P18336190103302513445

`A124779(n)%A372704(n+1)`
-/

namespace A288381.P18336190103302513445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124779 n) (A372704 (n + 1))

end

end A288381.P18336190103302513445

namespace A288381

/-- `A124779(n)%A372704(n+1)` -/
def P18336190103302513445.Spec : Prop :=
  ∀ n, P18336190103302513445.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P4681983574449902248

`A075059(n)%A372704(n+1)`
-/

namespace A288381.P4681983574449902248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075059 n) (A372704 (n + 1))

end

end A288381.P4681983574449902248

namespace A288381

/-- `A075059(n)%A372704(n+1)` -/
def P4681983574449902248.Spec : Prop :=
  ∀ n, P4681983574449902248.a n = A288381 (n + 1)

end A288381

/-! ## A288381.P11946407734614958444

`A347523(A266414(n+1)²)`
-/

namespace A288381.P11946407734614958444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 (A266414 (n + 1) ^ 2).toNat

end

end A288381.P11946407734614958444

namespace A288381

/-- `A347523(A266414(n+1)²)` -/
def P11946407734614958444.Spec : Prop :=
  ∀ n, P11946407734614958444.a n = A288381 (n + 1)

end A288381

/-!
# A288382: Positions of 0 in A288381; complement of A288383.

The programs for A288382, the canonical program `A288382.P9811130411380799470` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288382 has offset 1).

The definition of A288382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288382.P17369809494464999667

`ogf((1-2x+x^3-x^4)/(1-4x+5x^2-2x^3))`
-/

namespace A288382.P17369809494464999667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 0, 1, -1] [1, -4, 5, -2] n

end

end A288382.P17369809494464999667

namespace A288382

/-- `ogf((1-2x+x^3-x^4)/(1-4x+5x^2-2x^3))` -/
def P17369809494464999667.Spec : Prop :=
  ∀ n, P17369809494464999667.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P3229161140953672636

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=8`
-/

namespace A288382.P3229161140953672636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 5, 8] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A288382.P3229161140953672636

namespace A288382

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P3229161140953672636.Spec : Prop :=
  ∀ n, P3229161140953672636.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P9811130411380799470

`ceil(2^(n-2)+n)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288382

/-- `ceil(2^(n-2)+n)` -/
def P9811130411380799470.Spec : Prop :=
  ∀ n, P9811130411380799470.a n = A288382 (n + 1)

theorem P9811130411380799470.correct : P9811130411380799470.Spec := by
  intro n
  simp only [A288382, Nat.add_sub_cancel]

end A288382

/-! ## A288382.P15723807567284647008

`2^((n-2)%∏{d}[n, #])+n`
-/

namespace A288382.P15723807567284647008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (Int.tmod ((n : ℤ) - 2) ((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) : ℤ) + (n : ℚ)

end

end A288382.P15723807567284647008

namespace A288382

/-- `2^((n-2)%∏{d}[n, #])+n` -/
def P15723807567284647008.Spec : Prop :=
  ∀ n, P15723807567284647008.a n = (A288382 (n + 1) : ℚ)

end A288382

/-! ## A288382.P12112039444226680495

`∑[2*a(n-1)-1]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A288382.P12112039444226680495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n f1 =>
  2 * f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288382.P12112039444226680495

namespace A288382

/-- `∑[2*a(n-1)-1]` -/
def P12112039444226680495.Spec : Prop :=
  ∀ n, P12112039444226680495.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P10339747352062160945

`2*(a(n-1)+1)-n` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A288382.P10339747352062160945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  2 * (a (n - 1) + 1) - (n : ℤ)

end

end A288382.P10339747352062160945

namespace A288382

/-- `2*(a(n-1)+1)-n` -/
def P10339747352062160945.Spec : Prop :=
  ∀ n, P10339747352062160945.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P11636506053366906015

`2*a(n-1)-(n-2)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A288382.P11636506053366906015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  2 * a (n - 1) - ((n : ℤ) - 2)

end

end A288382.P11636506053366906015

namespace A288382

/-- `2*a(n-1)-(n-2)` -/
def P11636506053366906015.Spec : Prop :=
  ∀ n, P11636506053366906015.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P216792597900677340

`∑[a(n-1)+a(n-1)-1]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A288382.P216792597900677340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288382.P216792597900677340

namespace A288382

/-- `∑[a(n-1)+a(n-1)-1]` -/
def P216792597900677340.Spec : Prop :=
  ∀ n, P216792597900677340.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P8999953056604724132

`∑[a(n-1)-(1-a(n-1))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A288382.P8999953056604724132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288382.P8999953056604724132

namespace A288382

/-- `∑[a(n-1)-(1-a(n-1))]` -/
def P8999953056604724132.Spec : Prop :=
  ∀ n, P8999953056604724132.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P8869053100125541608

`a(n-1)+a(n-1)+2-n` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A288382.P8869053100125541608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 1) + (a (n - 1) + (2 - (n : ℤ)))

end

end A288382.P8869053100125541608

namespace A288382

/-- `a(n-1)+a(n-1)+2-n` -/
def P8869053100125541608.Spec : Prop :=
  ∀ n, P8869053100125541608.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P2724721719108898330

`2-(n-a(n-1)-a(n-1))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A288382.P2724721719108898330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  2 - ((n : ℤ) - a (n - 1) - a (n - 1))

end

end A288382.P2724721719108898330

namespace A288382

/-- `2-(n-a(n-1)-a(n-1))` -/
def P2724721719108898330.Spec : Prop :=
  ∀ n, P2724721719108898330.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P17304807479065201959

`2^A289207(n)+n`
-/

namespace A288382.P17304807479065201959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A289207 n : ℤ) + (n : ℚ)

end

end A288382.P17304807479065201959

namespace A288382

/-- `2^A289207(n)+n` -/
def P17304807479065201959.Spec : Prop :=
  ∀ n, P17304807479065201959.a n = (A288382 (n + 1) : ℚ)

end A288382

/-! ## A288382.P5055061509931244414

`A329683(n)^(n-2)+n`
-/

namespace A288382.P5055061509931244414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329683 n : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (n : ℚ)

end

end A288382.P5055061509931244414

namespace A288382

/-- `A329683(n)^(n-2)+n` -/
def P5055061509931244414.Spec : Prop :=
  ∀ n, P5055061509931244414.a n = (A288382 (n + 1) : ℚ)

end A288382

/-! ## A288382.P13021006087821670171

`A046698(n+1)^(n-2)+n`
-/

namespace A288382.P13021006087821670171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046698 (n + 1) : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (n : ℚ)

end

end A288382.P13021006087821670171

namespace A288382

/-- `A046698(n+1)^(n-2)+n` -/
def P13021006087821670171.Spec : Prop :=
  ∀ n, P13021006087821670171.a n = (A288382 (n + 1) : ℚ)

end A288382

/-! ## A288382.P9365845466669651962

`A094373(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A288382.P9365845466669651962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A094373 (n - 2) + a (n - 1)

end

end A288382.P9365845466669651962

namespace A288382

/-- `A094373(n-2)+a(n-1)` -/
def P9365845466669651962.Spec : Prop :=
  ∀ n, P9365845466669651962.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P18276467885453301283

`A000032(C(n, n²))^(n-2)+n`
-/

namespace A288382.P18276467885453301283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (Nat.choose n (n ^ 2)) : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (n : ℚ)

end

end A288382.P18276467885453301283

namespace A288382

/-- `A000032(C(n, n²))^(n-2)+n` -/
def P18276467885453301283.Spec : Prop :=
  ∀ n, P18276467885453301283.a n = (A288382 (n + 1) : ℚ)

end A288382

/-! ## A288382.P15598990591222506236

`A166444(A028310(n))+n`
-/

namespace A288382.P15598990591222506236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (A028310 n).toNat + (n : ℤ)

end

end A288382.P15598990591222506236

namespace A288382

/-- `A166444(A028310(n))+n` -/
def P15598990591222506236.Spec : Prop :=
  ∀ n, P15598990591222506236.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P11709130434713588082

`A254667(n)+A034008(n)`
-/

namespace A288382.P11709130434713588082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 n + A034008 n

end

end A288382.P11709130434713588082

namespace A288382

/-- `A254667(n)+A034008(n)` -/
def P11709130434713588082.Spec : Prop :=
  ∀ n, P11709130434713588082.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P16144821833833346431

`A000079(A289207(n))+n`
-/

namespace A288382.P16144821833833346431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A289207 n).toNat + (n : ℤ)

end

end A288382.P16144821833833346431

namespace A288382

/-- `A000079(A289207(n))+n` -/
def P16144821833833346431.Spec : Prop :=
  ∀ n, P16144821833833346431.a n = A288382 (n + 1)

end A288382

/-! ## A288382.P1658489945464801716

`A323227(n)-A157928(n)`
-/

namespace A288382.P1658489945464801716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323227 n - A157928 n

end

end A288382.P1658489945464801716

namespace A288382

/-- `A323227(n)-A157928(n)` -/
def P1658489945464801716.Spec : Prop :=
  ∀ n, P1658489945464801716.a n = A288382 (n + 1)

end A288382

/-!
# A288383: Positions of 1 in A288381; complement of A288382.

The programs for A288383, the canonical program `A288383.P13892600452980501027` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288383 has offset 1).

The definition of A288383 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288383.P7383444071402895667

`floor(log2(1+n)+n)+4`
-/

namespace A288383.P7383444071402895667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (1 + n : ℝ) + (n : ℝ)⌋ + 4

end

end A288383.P7383444071402895667

namespace A288383

/-- `floor(log2(1+n)+n)+4` -/
def P7383444071402895667.Spec : Prop :=
  ∀ n, P7383444071402895667.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P6499993521284786106

`∑[2^C(2, ∏{p}[1+n, #])]`
-/

namespace A288383.P6499993521284786106
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.choose 2 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P6499993521284786106

namespace A288383

/-- `∑[2^C(2, ∏{p}[1+n, #])]` -/
def P6499993521284786106.Spec : Prop :=
  ∀ n, (P6499993521284786106.a n : ℤ) = A288383 (n + 1)

end A288383

/-! ## A288383.P6806693383271975724

`∑[floor(root(2, ∏{p}[n+1, #])²)]`
-/

namespace A288383.P6806693383271975724
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 : ℝ) ^ (1 / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℝ))) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P6806693383271975724

namespace A288383

/-- `∑[floor(root(2, ∏{p}[n+1, #])²)]` -/
def P6806693383271975724.Spec : Prop :=
  ∀ n, P6806693383271975724.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P13892600452980501027

`∑[n%a(floor(n/2))+1]` with `a(0)=4`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288383

/-- `∑[n%a(floor(n/2))+1]` -/
def P13892600452980501027.Spec : Prop :=
  ∀ n, (P13892600452980501027.a n : ℤ) = A288383 (n + 1)

theorem P13892600452980501027.correct : P13892600452980501027.Spec := by
  intro n
  simp only [A288383, Nat.add_sub_cancel]

end A288383

/-! ## A288383.P16992825385933109910

`∑[gcd(n+1, a(floor(n/2)))]` with `a(0)=4`
-/

namespace A288383.P16992825385933109910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  Nat.gcd (n + 1) (f1 ⌊(n : ℚ) / 2⌋.toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P16992825385933109910

namespace A288383

/-- `∑[gcd(n+1, a(floor(n/2)))]` -/
def P16992825385933109910.Spec : Prop :=
  ∀ n, (P16992825385933109910.a n : ℤ) = A288383 (n + 1)

end A288383

/-! ## A288383.P3590595061068019115

`∑[ceil(4/(∑{p}[n+1, #]+1))]`
-/

namespace A288383.P3590595061068019115
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈4 / ((∑ p ∈ Nat.primeFactors (f2 n), p + 1 : ℕ) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P3590595061068019115

namespace A288383

/-- `∑[ceil(4/(∑{p}[n+1, #]+1))]` -/
def P3590595061068019115.Spec : Prop :=
  ∀ n, P3590595061068019115.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P3022013665468718694

`∑[ceil(4/∏{p}[n+1, #+1])]`
-/

namespace A288383.P3022013665468718694
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈4 / ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P3022013665468718694

namespace A288383

/-- `∑[ceil(4/∏{p}[n+1, #+1])]` -/
def P3022013665468718694.Spec : Prop :=
  ∀ n, P3022013665468718694.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P8999391521692055751

`∑[2^floor(2/∏{p}[n+1, #])]`
-/

namespace A288383.P8999391521692055751
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊2 / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P8999391521692055751

namespace A288383

/-- `∑[2^floor(2/∏{p}[n+1, #])]` -/
def P8999391521692055751.Spec : Prop :=
  ∀ n, P8999391521692055751.a n = (A288383 (n + 1) : ℚ)

end A288383

/-! ## A288383.P6291976594922473191

`∑[C(3, ∏{p}[1+n, #]+1)+1]`
-/

namespace A288383.P6291976594922473191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (∏ p ∈ Nat.primeFactors (f2 n), p + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P6291976594922473191

namespace A288383

/-- `∑[C(3, ∏{p}[1+n, #]+1)+1]` -/
def P6291976594922473191.Spec : Prop :=
  ∀ n, (P6291976594922473191.a n : ℤ) = A288383 (n + 1)

end A288383

/-! ## A288383.P5509987899678659477

`ceil(∑[2*(or(n, n+1)+1)]/(n+1))`
-/

namespace A288383.P5509987899678659477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.lor n (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 1 : ℚ)⌉

end

end A288383.P5509987899678659477

namespace A288383

/-- `ceil(∑[2*(or(n, n+1)+1)]/(n+1))` -/
def P5509987899678659477.Spec : Prop :=
  ∀ n, P5509987899678659477.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P13567608734047238675

`∑[gcd(4, A319785(n))]`
-/

namespace A288383.P13567608734047238675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 4 (A319785 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P13567608734047238675

namespace A288383

/-- `∑[gcd(4, A319785(n))]` -/
def P13567608734047238675.Spec : Prop :=
  ∀ n, (P13567608734047238675.a n : ℤ) = A288383 (n + 1)

end A288383

/-! ## A288383.P12045592074944919425

`∑[floor(root(4, A006530(n+1)))]`
-/

namespace A288383.P12045592074944919425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 : ℝ) ^ (1 / (A006530 (n + 1) : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P12045592074944919425

namespace A288383

/-- `∑[floor(root(4, A006530(n+1)))]` -/
def P12045592074944919425.Spec : Prop :=
  ∀ n, P12045592074944919425.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P3433799791887992832

`∑[A219032(a(n-A006257(n)))]` with `a(0)=4`
-/

namespace A288383.P3433799791887992832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A219032 (f1 ((n : ℤ) - A006257 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P3433799791887992832

namespace A288383

/-- `∑[A219032(a(n-A006257(n)))]` -/
def P3433799791887992832.Spec : Prop :=
  ∀ n, P3433799791887992832.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P7124621026210795920

`∑[A002265(a(A302436(n)-1)+4)]` with `a(0)=4`
-/

namespace A288383.P7124621026210795920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A002265 (f1 (A302436 n - 1).toNat + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P7124621026210795920

namespace A288383

/-- `∑[A002265(a(A302436(n)-1)+4)]` -/
def P7124621026210795920.Spec : Prop :=
  ∀ n, P7124621026210795920.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P12541578486933727490

`ceil(log2(A004770(n+2))+n)`
-/

namespace A288383.P12541578486933727490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A004770 (n + 2) : ℝ) + (n : ℝ)⌉

end

end A288383.P12541578486933727490

namespace A288383

/-- `ceil(log2(A004770(n+2))+n)` -/
def P12541578486933727490.Spec : Prop :=
  ∀ n, P12541578486933727490.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P9945564033499729582

`A020725(A288134(n+1))`
-/

namespace A288383.P9945564033499729582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A288134 (n + 1)).toNat

end

end A288383.P9945564033499729582

namespace A288383

/-- `A020725(A288134(n+1))` -/
def P9945564033499729582.Spec : Prop :=
  ∀ n, P9945564033499729582.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P5516747767064284687

`filter[A344180(n), A288381(#)]`
-/

namespace A288383.P5516747767064284687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288381 (f1 j).toNat = 1) n)

end

end A288383.P5516747767064284687

namespace A288383

/-- `filter[A344180(n), A288381(#)]` -/
def P5516747767064284687.Spec : Prop :=
  ∀ n, P5516747767064284687.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P9906081013399043856

`fp[fp[log2(n+2)+n+3]]`
-/

namespace A288383.P9906081013399043856
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (n + 2 : ℝ) + (n + 3 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A288383.P9906081013399043856

namespace A288383

/-- `fp[fp[log2(n+2)+n+3]]` -/
def P9906081013399043856.Spec : Prop :=
  ∀ n, (P9906081013399043856.a n : ℤ) = A288383 (n + 1)

end A288383

/-! ## A288383.P3003981814440652677

`filter[A092942(n+1), A288381(#)]`
-/

namespace A288383.P3003981814440652677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288381 (f1 j).toNat = 1) n)

end

end A288383.P3003981814440652677

namespace A288383

/-- `filter[A092942(n+1), A288381(#)]` -/
def P3003981814440652677.Spec : Prop :=
  ∀ n, P3003981814440652677.a n = A288383 (n + 1)

end A288383

/-! ## A288383.P7426201887470073224

`∑[ratio[A062383(2*n)]]`
-/

namespace A288383.P7426201887470073224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062383 (2 * n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288383.P7426201887470073224

namespace A288383

/-- `∑[ratio[A062383(2*n)]]` -/
def P7426201887470073224.Spec : Prop :=
  ∀ n, P7426201887470073224.a n = (A288383 (n + 1) : ℚ)

end A288383

/-!
# A288384: a(n) is the n-th term of the leading column of the right triangle in A274650 minus n.

The programs for A288384, there is no canonical definition to state claims against.
-/

/-! ## A288384.P16740159408918368065

`A286294(n)-n`
-/

namespace A288384.P16740159408918368065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n - (n : ℤ)

end

end A288384.P16740159408918368065

/-! ## A288384.P2392226848776094544

`A274650(∑[n])-n`
-/

namespace A288384.P2392226848776094544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274650 (∑ j ∈ Finset.range (n + 1), f1 j) - (n : ℤ)

end

end A288384.P2392226848776094544

/-! ## A288384.P15560669691063638599

`Δ[A288424(abs(1-n))]`
-/

namespace A288384.P15560669691063638599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288424 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288384.P15560669691063638599

/-! ## A288384.P12667305444397980684

`A308181(∑[ceil(n/2)])-n`
-/

namespace A288384.P12667305444397980684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308181 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A288384.P12667305444397980684

/-! ## A288384.P15016981144189046988

`A274651(∑[n]+1)-(n+1)`
-/

namespace A288384.P15016981144189046988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274651 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - (n + 1 : ℤ)

end

end A288384.P15016981144189046988

/-!
# A288386: Number T(n,k) of Dyck paths of semilength n such that no positive level has fewer than k peaks; triangle T(n,k), n >= 0, 0 <= k <= n, read by rows.

The programs for A288386, there is no canonical definition to state claims against.
-/

/-! ## A288386.P16262646655639604980

`gcd(A027656(A056506(n)), A062993(n))`
-/

namespace A288386.P16262646655639604980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027656 (A056506 n).toNat) (A062993 n)

end

end A288386.P16262646655639604980

/-!
# A288387: Number T(n,k) of Dyck paths of semilength n such that the minimal number of peaks over all positive levels equals k; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A288387, there is no canonical definition to state claims against.
-/

/-! ## A288387.P14273121252797294650

`A288386(n)-A288386(n+1)%A092392(n)`
-/

namespace A288387.P14273121252797294650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288386 n - Int.tmod (A288386 (n + 1)) (A092392 n)

end

end A288387.P14273121252797294650

/-! ## A288387.P5318479861060677557

`A059252(ceil(exp(A065600(n))))`
-/

namespace A288387.P5318479861060677557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059252 ⌈Real.exp (A065600 n : ℝ)⌉.toNat

end

end A288387.P5318479861060677557

/-! ## A288387.P9287914202982347788

`A059906(ceil(exp(A065600(n))))`
-/

namespace A288387.P9287914202982347788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059906 ⌈Real.exp (A065600 n : ℝ)⌉.toNat

end

end A288387.P9287914202982347788

/-! ## A288387.P17058530273576777677

`(A117707(A198261(n))^7)%9`
-/

namespace A288387.P17058530273576777677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117707 (A198261 n).toNat ^ 7) 9

end

end A288387.P17058530273576777677

/-!
# A288388: Number of Dyck paths of semilength n such that the number of peaks in each level is a Fibonacci number.

The programs for A288388, there is no canonical definition to state claims against.
-/

/-! ## A288388.P4001872985993683194

`A261585(A056040(n)+A017936(n+1))`
-/

namespace A288388.P4001872985993683194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (A056040 n + A017936 (n + 1)).toNat

end

end A288388.P4001872985993683194

/-! ## A288388.P10783162251935883429

`A184967(A000085(n))`
-/

namespace A288388.P10783162251935883429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184967 (A000085 n).toNat

end

end A288388.P10783162251935883429

/-! ## A288388.P17611518163548324719

`A317709(A059019(n))`
-/

namespace A288388.P17611518163548324719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317709 (A059019 n).toNat

end

end A288388.P17611518163548324719

/-!
# A288390: Number of Dyck paths of semilength n such that the number of peaks in each positive level is a term of this sequence.

The programs for A288390, there is no canonical definition to state claims against.
-/

/-! ## A288390.P10275169174706660269

`or(A000625(n), A007966(A005628(n)))`
-/

namespace A288390.P10275169174706660269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000625 n) (A007966 (A005628 n).toNat)

end

end A288390.P10275169174706660269

/-! ## A288390.P6211077672686751954

`or(A000625(n), A212493(A309861(n)))`
-/

namespace A288390.P6211077672686751954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000625 n) (A212493 (A309861 n).toNat)

end

end A288390.P6211077672686751954

/-! ## A288390.P9765865596250561035

`or(A000625(n), A007966(A000620(n+1)))`
-/

namespace A288390.P9765865596250561035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000625 n) (A007966 (A000620 (n + 1)).toNat)

end

end A288390.P9765865596250561035

/-! ## A288390.P3316777214712071113

`or(A000625(n), A236362(A032096(n+1)))`
-/

namespace A288390.P3316777214712071113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000625 n) (A236362 (A032096 (n + 1)).toNat)

end

end A288390.P3316777214712071113

/-! ## A288390.P11961755088717551325

`or(A236362(A032096(n+1)), A293500(n+1))`
-/

namespace A288390.P11961755088717551325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A236362 (A032096 (n + 1)).toNat) (A293500 (n + 1))

end

end A288390.P11961755088717551325

/-!
# A288391: Expansion of Product_{k>=1} 1/(1 - x^k)^(sigma_3(k)).

The programs for A288391, there is no canonical definition to state claims against.
-/

/-! ## A288391.P6732216824027076969

`A321876(∑[n+3]+n+3)`
-/

namespace A288391.P6732216824027076969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321876 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A288391.P6732216824027076969

/-!
# A288393: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 454", based on the 5-celled von Neumann neighborhood.

The programs for A288393, there is no canonical definition to state claims against.
-/

/-! ## A288393.P1128893123053418985

`C(2, n+2)+A000042(n+1)-A289963(n)`
-/

namespace A288393.P1128893123053418985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) + (A000042 (n + 1) - A289963 n)

end

end A288393.P1128893123053418985

/-! ## A288393.P16492638771343906615

`A000042(n+1)%A289963(A028310(n))`
-/

namespace A288393.P16492638771343906615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A289963 (A028310 n).toNat)

end

end A288393.P16492638771343906615

/-! ## A288393.P13813757895083085613

`A288394(n)+A289964(n)-A289963(n)`
-/

namespace A288393.P13813757895083085613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288394 n + (A289964 n - A289963 n)

end

end A288393.P13813757895083085613

/-! ## A288393.P16703822838202506051

`A000042(n+1)+A000007(n)-A289963(n)`
-/

namespace A288393.P16703822838202506051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + (A000007 n - A289963 n)

end

end A288393.P16703822838202506051

/-! ## A288393.P16405558888203770874

`or(A000042(n+1)-A289963(n), A019590(n+1))`
-/

namespace A288393.P16405558888203770874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000042 (n + 1) - A289963 n) (A019590 (n + 1))

end

end A288393.P16405558888203770874

/-!
# A288394: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 454", based on the 5-celled von Neumann neighborhood.

The programs for A288394, there is no canonical definition to state claims against.
-/

/-! ## A288394.P5699147626673012915

`A289038(n)+A288050(n)-A289964(n)`
-/

namespace A288394.P5699147626673012915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A289964 n

end

end A288394.P5699147626673012915

/-! ## A288394.P15137467122149975140

`A288903(n)+A288503(n)-A289964(n)`
-/

namespace A288394.P15137467122149975140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288903 n + A288503 n - A289964 n

end

end A288394.P15137467122149975140

/-! ## A288394.P15150651210579138024

`A289406(n)+A288012(n)-A289964(n)`
-/

namespace A288394.P15150651210579138024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A289964 n

end

end A288394.P15150651210579138024

/-! ## A288394.P9819199387173964152

`A289376(n)+A288436(n)-A289964(n)`
-/

namespace A288394.P9819199387173964152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289376 n + A288436 n - A289964 n

end

end A288394.P9819199387173964152

/-! ## A288394.P14312177312581592365

`A289527(n)+A288300(n)-A289964(n)`
-/

namespace A288394.P14312177312581592365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A289964 n

end

end A288394.P14312177312581592365

/-! ## A288394.P13095812721974763301

`A289937(n)+A288121(n)-A289964(n)`
-/

namespace A288394.P13095812721974763301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289937 n + A288121 n - A289964 n

end

end A288394.P13095812721974763301

/-! ## A288394.P12649434884453698480

`A289461(n)+A288764(n)-A289964(n)`
-/

namespace A288394.P12649434884453698480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289461 n + A288764 n - A289964 n

end

end A288394.P12649434884453698480

/-! ## A288394.P8804593350060146289

`A288393(n)+A289963(n)-A289964(n)`
-/

namespace A288394.P8804593350060146289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288393 n + (A289963 n - A289964 n)

end

end A288394.P8804593350060146289

/-! ## A288394.P16652234394991904871

`A288642(n)+A289929(n)-A289964(n)`
-/

namespace A288394.P16652234394991904871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288642 n + (A289929 n - A289964 n)

end

end A288394.P16652234394991904871

/-! ## A288394.P5048728274589530847

`A288643(n)+A289930(n)-A289964(n)`
-/

namespace A288394.P5048728274589530847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288643 n + (A289930 n - A289964 n)

end

end A288394.P5048728274589530847

/-! ## A288394.P6605665784255537224

`A000042(n+1)+A057428(n)*A289964(n)`
-/

namespace A288394.P6605665784255537224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A289964 n

end

end A288394.P6605665784255537224

/-!
# A288395: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 454", based on the 5-celled von Neumann neighborhood.

The programs for A288395, there is no canonical definition to state claims against.
-/

/-! ## A288395.P13937705678312892013

`A198633(n)-(A289965(n)+1)`
-/

namespace A288395.P13937705678312892013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n - (A289965 n + 1)

end

end A288395.P13937705678312892013

/-! ## A288395.P10098614904149756757

`A126646(n)%A289965(A028310(n))`
-/

namespace A288395.P10098614904149756757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126646 n) (A289965 (A028310 n).toNat)

end

end A288395.P10098614904149756757

/-! ## A288395.P13690834832420101003

`A289939(n)+A288124(n)-A289965(n)`
-/

namespace A288395.P13690834832420101003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289939 n + A288124 n - A289965 n

end

end A288395.P13690834832420101003

/-! ## A288395.P5894750662402454076

`A288396(n)+A289966(n)-A289965(n)`
-/

namespace A288395.P5894750662402454076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288396 n + (A289966 n - A289965 n)

end

end A288395.P5894750662402454076

/-! ## A288395.P11289399260221310002

`A288644(n)+A289931(n)-A289965(n)`
-/

namespace A288395.P11289399260221310002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288644 n + (A289931 n - A289965 n)

end

end A288395.P11289399260221310002

/-! ## A288395.P6599938665740477854

`A288645(n)+A289932(n)-A289965(n)`
-/

namespace A288395.P6599938665740477854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288645 n + (A289932 n - A289965 n)

end

end A288395.P6599938665740477854

/-! ## A288395.P4148339016274800411

`A126646(n)-A289965(n)%A289929(n)`
-/

namespace A288395.P4148339016274800411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289965 n) (A289929 n)

end

end A288395.P4148339016274800411

/-!
# A288396: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 454", based on the 5-celled von Neumann neighborhood.

The programs for A288396, there is no canonical definition to state claims against.
-/

/-! ## A288396.P1822486998665497202

`and(-A289966(n), A095121(n))`
-/

namespace A288396.P1822486998665497202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A289966 n) (A095121 n)

end

end A288396.P1822486998665497202

/-! ## A288396.P2907198730657729190

`A288395(n)+A289965(n)-A289966(n)`
-/

namespace A288396.P2907198730657729190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288395 n + (A289965 n - A289966 n)

end

end A288396.P2907198730657729190

/-! ## A288396.P9234571240209275252

`A288644(n)+A289931(n)-A289966(n)`
-/

namespace A288396.P9234571240209275252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288644 n + (A289931 n - A289966 n)

end

end A288396.P9234571240209275252

/-! ## A288396.P7931194288848695642

`A288645(n)+A289932(n)-A289966(n)`
-/

namespace A288396.P7931194288848695642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288645 n + (A289932 n - A289966 n)

end

end A288396.P7931194288848695642

/-! ## A288396.P5601918582228659408

`A126646(n)-A289966(n)%A289929(n)`
-/

namespace A288396.P5601918582228659408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289966 n) (A289929 n)

end

end A288396.P5601918582228659408

/-!
# A288397: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 457", based on the 5-celled von Neumann neighborhood.

The programs for A288397, there is no canonical definition to state claims against.
-/

/-! ## A288397.P1964069469006509644

`A007088(A288399(n))`
-/

namespace A288397.P1964069469006509644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288399 n).toNat

end

end A288397.P1964069469006509644

/-! ## A288397.P9893176578454619160

`A185544(2*A288399(n))`
-/

namespace A288397.P9893176578454619160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288399 n).toNat

end

end A288397.P9893176578454619160

/-!
# A288398: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 457", based on the 5-celled von Neumann neighborhood.

The programs for A288398, there is no canonical definition to state claims against.
-/

/-! ## A288398.P18034736897520683072

`A007088(A288400(n))`
-/

namespace A288398.P18034736897520683072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288400 n).toNat

end

end A288398.P18034736897520683072

/-! ## A288398.P9293220318241967085

`A185544(2*A288400(n))`
-/

namespace A288398.P9293220318241967085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288400 n).toNat

end

end A288398.P9293220318241967085

/-! ## A288398.P5579438506754126579

`A288009(A094842(n+4)*A201992(n))`
-/

namespace A288398.P5579438506754126579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288009 (A094842 (n + 4) * A201992 n).toNat

end

end A288398.P5579438506754126579

/-!
# A288399: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 457", based on the 5-celled von Neumann neighborhood.

The programs for A288399, there is no canonical definition to state claims against.
-/

/-! ## A288399.P3434635251883699235

`A288433(n)+A056557(A291113(n))`
-/

namespace A288399.P3434635251883699235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288433 n + A056557 (A291113 n).toNat

end

end A288399.P3434635251883699235

/-! ## A288399.P1357288350606270394

`A288663(n)+A056557(A291113(n))`
-/

namespace A288399.P1357288350606270394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288663 n + A056557 (A291113 n).toNat

end

end A288399.P1357288350606270394

/-! ## A288399.P7654180013496533509

`or(A036384(A010750(n)), A288433(n))`
-/

namespace A288399.P7654180013496533509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A036384 (A010750 n).toNat) (A288433 n)

end

end A288399.P7654180013496533509

/-! ## A288399.P11222515241722548362

`or(A036384(A010750(n)), A288663(n))`
-/

namespace A288399.P11222515241722548362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A036384 (A010750 n).toNat) (A288663 n)

end

end A288399.P11222515241722548362

