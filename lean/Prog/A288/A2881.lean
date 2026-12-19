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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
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
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B007.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A288100: Number of solutions to x^5 + y^5 = z^5 mod n.

The programs for A288100, there is no canonical definition to state claims against.
-/

/-! ## A288100.P4843024915675688686

`A288102(A062399(n+1))`
-/

namespace A288100.P4843024915675688686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288102 (A062399 (n + 1)).toNat

end

end A288100.P4843024915675688686

/-! ## A288100.P8811790450068154208

`A288102(n+1)%Δ[A246446(n+3)]`
-/

namespace A288100.P8811790450068154208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246446 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288102 (n + 1)) (f1 (n + 1) - f1 n)

end

end A288100.P8811790450068154208

/-!
# A288105: Number of solutions to x^10 + y^10 = z^10 mod n.

The programs for A288105, there is no canonical definition to state claims against.
-/

/-! ## A288105.P1482556744353422681

`A050873(A007837(n))*A062775(n+1)`
-/

namespace A288105.P1482556744353422681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (A007837 n).toNat * A062775 (n + 1)

end

end A288105.P1482556744353422681

/-! ## A288105.P7374398233132290956

`A051194(A148197(n))*A062775(n+1)`
-/

namespace A288105.P7374398233132290956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051194 (A148197 n).toNat * A062775 (n + 1)

end

end A288105.P7374398233132290956

/-! ## A288105.P13076321490710165707

`A031280(A293734(n))*A062775(n+1)`
-/

namespace A288105.P13076321490710165707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031280 (A293734 n).toNat * A062775 (n + 1)

end

end A288105.P13076321490710165707

/-! ## A288105.P17773501293787697153

`A062775(n+1)*A341969(A091965(n))`
-/

namespace A288105.P17773501293787697153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062775 (n + 1) * A341969 (A091965 n).toNat

end

end A288105.P17773501293787697153

/-! ## A288105.P2440396087207860640

`A062775(n+1)*A290105(A225588(n))`
-/

namespace A288105.P2440396087207860640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062775 (n + 1) * A290105 (A225588 n).toNat

end

end A288105.P2440396087207860640

/-!
# A288106: Fixed point of the mapping 00->0010, 1->00, starting with 00.

The programs for A288106, there is no canonical definition to state claims against.
-/

/-! ## A288106.P4839825885522717996

`Δ[fp[A287184(n+1)]]`
-/

namespace A288106.P4839825885522717996
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287184 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288106.P4839825885522717996

/-! ## A288106.P1550443114511181684

`char[A287184(1+n)-1]`
-/

namespace A288106.P1550443114511181684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287184 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288106.P1550443114511181684

/-! ## A288106.P10765406874678546609

`char[comp[A287183(1+n)-1]]`
-/

namespace A288106.P10765406874678546609
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287183 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288106.P10765406874678546609

/-! ## A288106.P9975545151761272386

`1-char[A287183(n+1)-1]`
-/

namespace A288106.P9975545151761272386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287183 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288106.P9975545151761272386

/-! ## A288106.P1883138499872102048

`char[abs(A287184(A065033(n))-1)]`
-/

namespace A288106.P1883138499872102048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A287184 (A065033 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288106.P1883138499872102048

/-! ## A288106.P12969256133186979720

`char[abs(A287184(A152271(n))-1)]`
-/

namespace A288106.P12969256133186979720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A287184 (A152271 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288106.P12969256133186979720

/-! ## A288106.P13535788139243588956

`A003415(Δ[char[A287184(n+1)]]+1)`
-/

namespace A288106.P13535788139243588956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287184 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288106.P13535788139243588956

/-! ## A288106.P2322610798528726015

`A032741(Δ[char[A287184(n+1)]]+1)`
-/

namespace A288106.P2322610798528726015
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287184 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288106.P2322610798528726015

/-! ## A288106.P13185871708807134265

`char[A023443(comp[A287183(n+1)])]`
-/

namespace A288106.P13185871708807134265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287183 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288106.P13185871708807134265

/-!
# A288107: Numbers k such that p = prime(k) + prime(k+1) + prime(k+2), q = p + prime(k+3) + prime(k+4) and r = q + prime(k+5) + prime(k+6) are all prime.

The programs for A288107, there is no canonical definition to state claims against.
-/

/-! ## A288107.P5865135820152511422

`A000720(A370139(n+1))`
-/

namespace A288107.P5865135820152511422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A370139 (n + 1)).toNat

end

end A288107.P5865135820152511422

/-! ## A288107.P4043421079923867375

`A061395(A370139(1+n))`
-/

namespace A288107.P4043421079923867375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A370139 (1 + n)).toNat

end

end A288107.P4043421079923867375

/-! ## A288107.P5239992289949542376

`A304818(or(1, A370139(n+1)))`
-/

namespace A288107.P5239992289949542376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304818 (Int.lor 1 (A370139 (n + 1))).toNat

end

end A288107.P5239992289949542376

/-! ## A288107.P6935020816991413906

`A204892(A370139(n+1)-2)`
-/

namespace A288107.P6935020816991413906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A370139 (n + 1) - 2).toNat

end

end A288107.P6935020816991413906

/-!
# A288108: Number T(n,k) of Dyck paths of semilength n such that each level has exactly k peaks or no peaks; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A288108, there is no canonical definition to state claims against.
-/

/-! ## A288108.P6576702153186928073

`A287822(n)-A151755(A176420(n))`
-/

namespace A288108.P6576702153186928073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287822 n - A151755 (A176420 n).toNat

end

end A288108.P6576702153186928073

/-! ## A288108.P766932931684338559

`A287822(n)%A329534(A004767(n))`
-/

namespace A288108.P766932931684338559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287822 n) (A329534 (A004767 n).toNat)

end

end A288108.P766932931684338559

/-! ## A288108.P10819154902460974756

`and(A108337(A064045(n)), A287822(n))`
-/

namespace A288108.P10819154902460974756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108337 (A064045 n).toNat) (A287822 n)

end

end A288108.P10819154902460974756

/-! ## A288108.P11146697872312473268

`xor(A135814(A330942(n)), A238802(n))`
-/

namespace A288108.P11146697872312473268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A135814 (A330942 n).toNat) (A238802 n)

end

end A288108.P11146697872312473268

/-! ## A288108.P10143012915460701824

`A105972(A281446(n))`
-/

namespace A288108.P10143012915460701824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105972 (A281446 n).toNat

end

end A288108.P10143012915460701824

/-!
# A288109: Number of Dyck paths of semilength n such that all levels with peaks have exactly the same number of peaks.

The programs for A288109, there is no canonical definition to state claims against.
-/

/-! ## A288109.P5493304861134716217

`A350945(A035055(n+1))`
-/

namespace A288109.P5493304861134716217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350945 (A035055 (n + 1)).toNat

end

end A288109.P5493304861134716217

/-! ## A288109.P11576035535757567858

`A178976(A117524(2*n+3)+1)+1`
-/

namespace A288109.P11576035535757567858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178976 (A117524 (2 * n + 3) + 1).toNat + 1

end

end A288109.P11576035535757567858

/-!
# A288110: Number of Dyck paths of semilength n such that each level has exactly three peaks or no peaks.

The programs for A288110, there is no canonical definition to state claims against.
-/

/-! ## A288110.P15881273995587346231

`A288108(∑[char[2]+n]+2)`
-/

namespace A288110.P15881273995587346231
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288108 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A288110.P15881273995587346231

/-! ## A288110.P7970097093609494287

`A002260(A082938(n))-A284848(n+1)`
-/

namespace A288110.P7970097093609494287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A082938 n).toNat - A284848 (n + 1)

end

end A288110.P7970097093609494287

/-! ## A288110.P10569085259426092936

`A322111(A007094(n))-∑{e}[n+1, or(1, #-1)]`
-/

namespace A288110.P10569085259426092936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322111 (A007094 n).toNat - ∑ p ∈ Nat.primeFactors (f1 n), Int.lor 1 ((Nat.factorization (f1 n) p : ℤ) - 1)

end

end A288110.P10569085259426092936

/-! ## A288110.P8926039031248278738

`A094266(lcm(A221718(n), A294950(n)))`
-/

namespace A288110.P8926039031248278738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094266 (Int.lcm (A221718 n) (A294950 n))

end

end A288110.P8926039031248278738

/-! ## A288110.P2345562524050862731

`C(A191321(n), A014675(A335700(n)))`
-/

namespace A288110.P2345562524050862731
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A191321 n).toNat (A014675 (A335700 n).toNat).toNat

end

end A288110.P2345562524050862731

/-!
# A288111: Number of Dyck paths of semilength n such that each level has exactly four peaks or no peaks.

The programs for A288111, there is no canonical definition to state claims against.
-/

/-! ## A288111.P13951767076623704485

`A288108(A145018(n+1)%A143689(n))`
-/

namespace A288111.P13951767076623704485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288108 (Int.tmod (A145018 (n + 1)) (A143689 n)).toNat

end

end A288111.P13951767076623704485

/-! ## A288111.P932819668284600404

`A288108(A300404(n)+∑[n])`
-/

namespace A288111.P932819668284600404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288108 (A300404 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A288111.P932819668284600404

/-! ## A288111.P9653800624089563986

`A288108(A145018(n+1))%A163982(n)`
-/

namespace A288111.P9653800624089563986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288108 (A145018 (n + 1)).toNat) (A163982 n)

end

end A288111.P9653800624089563986

/-!
# A288112: Number of Dyck paths of semilength n such that each level has exactly five peaks or no peaks.

The programs for A288112, there is no canonical definition to state claims against.
-/

/-! ## A288112.P9732928979452048347

`A288108(A077169(n+C(2, n+2))+n)`
-/

namespace A288112.P9732928979452048347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288108 (A077169 (n + Nat.choose 2 (n + 2)) + (n : ℤ)).toNat

end

end A288112.P9732928979452048347

/-! ## A288112.P12194818109672818269

`A005428(n)-A064097(A340548(n+1))`
-/

namespace A288112.P12194818109672818269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005428 n - A064097 (A340548 (n + 1)).toNat

end

end A288112.P12194818109672818269

/-!
# A288113: Number of Dyck paths of semilength n such that each level has exactly six peaks or no peaks.

The programs for A288113, there is no canonical definition to state claims against.
-/

/-! ## A288113.P9316761475799405321

`A316893(A066213(n+1))`
-/

namespace A288113.P9316761475799405321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316893 (A066213 (n + 1)).toNat

end

end A288113.P9316761475799405321

/-! ## A288113.P8024458179762529637

`A319764(n)+A208276(A121208(n+1))`
-/

namespace A288113.P8024458179762529637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319764 n + A208276 (A121208 (n + 1)).toNat

end

end A288113.P8024458179762529637

/-! ## A288113.P14746005653800278409

`Δ[A003179(A079955(n+3))%A193053(n)]`
-/

namespace A288113.P14746005653800278409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003179 (A079955 (n + 3)).toNat) (A193053 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288113.P14746005653800278409

/-!
# A288114: Number of Dyck paths of semilength n such that each level has exactly seven peaks or no peaks.

The programs for A288114, there is no canonical definition to state claims against.
-/

/-! ## A288114.P3186655045030882708

`A288108(∑[A000045(∏{e}[n+1, #!])-1+n])`
-/

namespace A288114.P3186655045030882708
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p)) - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288108 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A288114.P3186655045030882708

/-!
# A288116: Number of Dyck paths of semilength n such that each level has exactly nine peaks or no peaks.

The programs for A288116, there is no canonical definition to state claims against.
-/

/-! ## A288116.P6364205450554015226

`A114516(A286316(n)^3)`
-/

namespace A288116.P6364205450554015226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114516 (A286316 n ^ 3).toNat

end

end A288116.P6364205450554015226

/-! ## A288116.P7679730814109412854

`A303534(10*A014378(n))`
-/

namespace A288116.P7679730814109412854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303534 (10 * A014378 n).toNat

end

end A288116.P7679730814109412854

/-! ## A288116.P4475150389375373847

`A178241(ceil(sqrt(A014378(n))))`
-/

namespace A288116.P4475150389375373847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178241 ⌈Real.sqrt (A014378 n : ℝ)⌉.toNat

end

end A288116.P4475150389375373847

/-! ## A288116.P11343786740762211768

`A004159(∑{#}[A014378(n), #])`
-/

namespace A288116.P11343786740762211768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A288116.P11343786740762211768

/-! ## A288116.P16270802570988902463

`A003056(ceil(sqrt(A026815(n)^n)))`
-/

namespace A288116.P16270802570988902463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 ⌈Real.sqrt (A026815 n ^ n : ℝ)⌉.toNat

end

end A288116.P16270802570988902463

/-!
# A288117: Number of Dyck paths of semilength n such that each level has exactly ten peaks or no peaks.

The programs for A288117, there is no canonical definition to state claims against.
-/

/-! ## A288117.P13772104130003352407

`A165582(A326632(n)^A006666(n+1))`
-/

namespace A288117.P13772104130003352407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165582 (SequenceMachineLib.roundAway ((A326632 n : ℚ) ^ (A006666 (n + 1) : ℤ))).toNat

end

end A288117.P13772104130003352407

/-!
# A288119: Lexicographically earliest sequence of distinct nonnegative terms such that, for any i and j >= 0, a(i+j) != a(i) + a(j).

The programs for A288119, the canonical program `A288119.P15365797661502115786` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288119 has offset 0).

The definition of A288119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288119.P15365797661502115786

`ogf((1-x+2x^2+x^3+2x^4-x^5+4x^6-x^7-x^8+3x^9)/(1-x-x^9+x^10))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288119

/-- `ogf((1-x+2x^2+x^3+2x^4-x^5+4x^6-x^7-x^8+3x^9)/(1-x-x^9+x^10))` -/
def P15365797661502115786.Spec : Prop :=
  ∀ n, P15365797661502115786.a n = A288119 n

theorem P15365797661502115786.correct : P15365797661502115786.Spec := by
  intro n
  simp only [A288119]

end A288119

/-! ## A288119.P9217322777058320822

`a(gcd(3, a(n-3)))+a(n-3)+2` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A288119.P9217322777058320822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (Nat.gcd 3 (a (n - 3))) + (a (n - 3) + 2)

end

end A288119.P9217322777058320822

namespace A288119

/-- `a(gcd(3, a(n-3)))+a(n-3)+2` -/
def P9217322777058320822.Spec : Prop :=
  ∀ n, (P9217322777058320822.a n : ℤ) = A288119 n

end A288119

/-! ## A288119.P9973419865755654113

`A057078(A194960(1+n))+A057078(n)+n`
-/

namespace A288119.P9973419865755654113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (A194960 (1 + n)).toNat + A057078 n + (n : ℤ)

end

end A288119.P9973419865755654113

namespace A288119

/-- `A057078(A194960(1+n))+A057078(n)+n` -/
def P9973419865755654113.Spec : Prop :=
  ∀ n, P9973419865755654113.a n = A288119 n

end A288119

/-! ## A288119.P18122845178754001795

`A004483(a(n-3)+3)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A288119.P18122845178754001795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  A004483 (a (n - 3) + 3).toNat

end

end A288119.P18122845178754001795

namespace A288119

/-- `A004483(a(n-3)+3)` -/
def P18122845178754001795.Spec : Prop :=
  ∀ n, P18122845178754001795.a n = A288119 n

end A288119

/-! ## A288119.P6379203978371023699

`A350667(A004773(n))-A008585(n)`
-/

namespace A288119.P6379203978371023699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350667 (A004773 n).toNat - A008585 n

end

end A288119.P6379203978371023699

namespace A288119

/-- `A350667(A004773(n))-A008585(n)` -/
def P6379203978371023699.Spec : Prop :=
  ∀ n, P6379203978371023699.a n = A288119 n

end A288119

/-! ## A288119.P248464195153244248

`A147534(A147534(n+1))-A102283(A004773(n))`
-/

namespace A288119.P248464195153244248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147534 (A147534 (n + 1)).toNat - A102283 (A004773 n).toNat

end

end A288119.P248464195153244248

namespace A288119

/-- `A147534(A147534(n+1))-A102283(A004773(n))` -/
def P248464195153244248.Spec : Prop :=
  ∀ n, P248464195153244248.a n = A288119 n

end A288119

/-!
# A288120: Number of partitions of n into distinct pentanacci numbers (with a single type of 1) (A001591).

The programs for A288120, there is no canonical definition to state claims against.
-/

/-! ## A288120.P16525623530386714093

`A133233(A090996(n)*A341775(n+4))`
-/

namespace A288120.P16525623530386714093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133233 (A090996 n * A341775 (n + 4)).toNat

end

end A288120.P16525623530386714093

/-! ## A288120.P12064219331350907506

`A059317(and(A000120(n), A351699(n+1)))`
-/

namespace A288120.P12064219331350907506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059317 (Int.land (A000120 n) (A351699 (n + 1))).toNat

end

end A288120.P12064219331350907506

/-! ## A288120.P10979240910297263

`A000161(and(A000120(n), A351699(n+1))²)`
-/

namespace A288120.P10979240910297263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (Int.land (A000120 n) (A351699 (n + 1)) ^ 2).toNat

end

end A288120.P10979240910297263

/-! ## A288120.P10213881806552495598

`A000389(and(A000120(n), A351699(n+1)))+1`
-/

namespace A288120.P10213881806552495598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 (Int.land (A000120 n) (A351699 (n + 1))).toNat + 1

end

end A288120.P10213881806552495598

/-! ## A288120.P7486252328554643719

`A056556(gcd(A179748(2+n), A319416(n)))`
-/

namespace A288120.P7486252328554643719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (Int.gcd (A179748 (2 + n)) (A319416 n))

end

end A288120.P7486252328554643719

/-! ## A288120.P7133559080824326800

`gcd(A191898(A162911(n+2)), A323054(n+1))`
-/

namespace A288120.P7133559080824326800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A191898 (A162911 (n + 2)).toNat) (A323054 (n + 1))

end

end A288120.P7133559080824326800

/-! ## A288120.P14406594286716884392

`A047884(gcd(A000120(n), A197457(2*n+1)))`
-/

namespace A288120.P14406594286716884392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047884 (Int.gcd (A000120 n) (A197457 (2 * n + 1)))

end

end A288120.P14406594286716884392

/-! ## A288120.P8775428979120409456

`A049076(∏{p}[n, A029942(#)])`
-/

namespace A288120.P8775428979120409456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049076 (∏ p ∈ Nat.primeFactors (f1 n), A029942 p).toNat

end

end A288120.P8775428979120409456

/-! ## A288120.P12230960400056046405

`gcd(A250120(A133188(n+1)), A327103(n))`
-/

namespace A288120.P12230960400056046405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A250120 (A133188 (n + 1)).toNat) (A327103 n)

end

end A288120.P12230960400056046405

/-!
# A288121: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 422", based on the 5-celled von Neumann neighborhood.

The programs for A288121, there is no canonical definition to state claims against.
-/

/-! ## A288121.P13531029259119941887

`A000042(n+1)%A289937(A028310(n))`
-/

namespace A288121.P13531029259119941887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A289937 (A028310 n).toNat)

end

end A288121.P13531029259119941887

/-! ## A288121.P14644690976606824537

`A000042(n+1)+A000007(n)-A289937(n)`
-/

namespace A288121.P14644690976606824537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + (A000007 n - A289937 n)

end

end A288121.P14644690976606824537

/-! ## A288121.P581809910874702906

`∑{d}[A288124(n), A007088(A000010(#))]`
-/

namespace A288121.P581809910874702906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007088 (A000010 d).toNat

end

end A288121.P581809910874702906

/-! ## A288121.P13693446709713480511

`A286863(n)-A010051(2^floor(n/2))`
-/

namespace A288121.P13693446709713480511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286863 n - A010051 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat

end

end A288121.P13693446709713480511

/-! ## A288121.P14768183404434559128

`A007088(A288124(n))`
-/

namespace A288121.P14768183404434559128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288124 n).toNat

end

end A288121.P14768183404434559128

/-!
# A288122: Number of partitions of n into prime Fibonacci numbers (A005478).

The programs for A288122, there is no canonical definition to state claims against.
-/

/-! ## A288122.P8748424033135932310

`Δ[A259361(∑[A083024(n)])]`
-/

namespace A288122.P8748424033135932310
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083024 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288122.P8748424033135932310

/-! ## A288122.P12237317565480393269

`A029147(n)-A053186(A008616(n))^A053742(n)`
-/

namespace A288122.P12237317565480393269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029147 n : ℚ) - (A053186 (A008616 n).toNat : ℚ) ^ (A053742 n : ℤ)

end

end A288122.P12237317565480393269

/-! ## A288122.P6831109522321458482

`A029147(n)-A053186(A008616(n))^A054552(n)`
-/

namespace A288122.P6831109522321458482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029147 n : ℚ) - (A053186 (A008616 n).toNat : ℚ) ^ (A054552 n : ℤ)

end

end A288122.P6831109522321458482

/-! ## A288122.P4555263811151832108

`A029147(n)-A053186(A008616(n))^A046002(n+1)`
-/

namespace A288122.P4555263811151832108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029147 n : ℚ) - (A053186 (A008616 n).toNat : ℚ) ^ (A046002 (n + 1) : ℤ)

end

end A288122.P4555263811151832108

/-! ## A288122.P1211016087727418026

`A029147(n)-A053186(A008616(n))^A177372(n+1)`
-/

namespace A288122.P1211016087727418026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029147 n : ℚ) - (A053186 (A008616 n).toNat : ℚ) ^ (A177372 (n + 1) : ℤ)

end

end A288122.P1211016087727418026

/-!
# A288123: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 422", based on the 5-celled von Neumann neighborhood.

The programs for A288123, there is no canonical definition to state claims against.
-/

/-! ## A288123.P13786476520898371621

`A290229(n)+A285772(n)-A289938(n)`
-/

namespace A288123.P13786476520898371621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290229 n + A285772 n - A289938 n

end

end A288123.P13786476520898371621

/-! ## A288123.P18408441781766550837

`A289929(n)+A288642(n)-A289938(n)`
-/

namespace A288123.P18408441781766550837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289929 n + A288642 n - A289938 n

end

end A288123.P18408441781766550837

/-! ## A288123.P14472341811580346348

`A288643(n)-(A289938(n)-A289930(n))`
-/

namespace A288123.P14472341811580346348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288643 n - (A289938 n - A289930 n)

end

end A288123.P14472341811580346348

/-! ## A288123.P15999587626441074217

`A000042(n+1)-A289938(n)%A304175(3*n+2)`
-/

namespace A288123.P15999587626441074217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A289938 n) (A304175 (3 * n + 2))

end

end A288123.P15999587626441074217

/-! ## A288123.P14327008964154607224

`A000035(A287505(n))*A286864(n)`
-/

namespace A288123.P14327008964154607224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A287505 n).toNat * A286864 n

end

end A288123.P14327008964154607224

/-!
# A288124: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 422", based on the 5-celled von Neumann neighborhood.

The programs for A288124, there is no canonical definition to state claims against.
-/

/-! ## A288124.P682415959260502215

`A095121(n)+1-A289939(n)`
-/

namespace A288124.P682415959260502215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A289939 n)

end

end A288124.P682415959260502215

/-! ## A288124.P6963017710871350801

`A198633(n)-(A289939(n)+1)`
-/

namespace A288124.P6963017710871350801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n - (A289939 n + 1)

end

end A288124.P6963017710871350801

/-! ## A288124.P1109312611386034645

`xor(record[A324821(n+1)], A289939(n))`
-/

namespace A288124.P1109312611386034645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A289939 n)

end

end A288124.P1109312611386034645

/-! ## A288124.P6678445560015918014

`A052955(A004277(n))-A289939(n)`
-/

namespace A288124.P6678445560015918014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A289939 n

end

end A288124.P6678445560015918014

/-! ## A288124.P13120050584827492780

`A126646(n)%A289939(A028310(n))`
-/

namespace A288124.P13120050584827492780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126646 n) (A289939 (A028310 n).toNat)

end

end A288124.P13120050584827492780

/-! ## A288124.P4762656769716362665

`xor(A289939(n), A324821(A008578(n+1)))`
-/

namespace A288124.P4762656769716362665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A289939 n) (A324821 (A008578 (n + 1)).toNat)

end

end A288124.P4762656769716362665

/-! ## A288124.P16249615549892443805

`A000007(n)+A126646(n)-A289939(n)`
-/

namespace A288124.P16249615549892443805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A126646 n - A289939 n)

end

end A288124.P16249615549892443805

/-!
# A288125: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 422", based on the 5-celled von Neumann neighborhood.

The programs for A288125, there is no canonical definition to state claims against.
-/

/-! ## A288125.P10705490697339459167

`and(-A289940(n), A095121(n))`
-/

namespace A288125.P10705490697339459167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A289940 n) (A095121 n)

end

end A288125.P10705490697339459167

/-! ## A288125.P2179355715633428792

`xor(record[A324821(1+n)], A289940(n))`
-/

namespace A288125.P2179355715633428792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A289940 n)

end

end A288125.P2179355715633428792

/-! ## A288125.P7507674385305131276

`A052955(A004277(n))-A289940(n)`
-/

namespace A288125.P7507674385305131276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A289940 n

end

end A288125.P7507674385305131276

/-! ## A288125.P18377439741374112629

`xor(A289940(n), A324821(A008578(n+1)))`
-/

namespace A288125.P18377439741374112629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A289940 n) (A324821 (A008578 (n + 1)).toNat)

end

end A288125.P18377439741374112629

/-! ## A288125.P1909178597882091575

`A000007(n)+A126646(n)-A289940(n)`
-/

namespace A288125.P1909178597882091575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A126646 n - A289940 n)

end

end A288125.P1909178597882091575

/-! ## A288125.P17854687427611239470

`A288124(n)+A289939(n)-A289940(n)`
-/

namespace A288125.P17854687427611239470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288124 n + (A289939 n - A289940 n)

end

end A288125.P17854687427611239470

/-! ## A288125.P7986121262292812294

`and(A126646(n)*A289940(n), A095121(n))`
-/

namespace A288125.P7986121262292812294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A126646 n * A289940 n) (A095121 n)

end

end A288125.P7986121262292812294

/-! ## A288125.P1945825738064402100

`and(A002023(n)-A289940(n), A095121(n))`
-/

namespace A288125.P1945825738064402100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002023 n - A289940 n) (A095121 n)

end

end A288125.P1945825738064402100

/-!
# A288126: Number of partitions of n-th triangular number (A000217) into distinct triangular parts.

The programs for A288126, there is no canonical definition to state claims against.
-/

/-! ## A288126.P17491216634780398766

`A024940(A000217(n))`
-/

namespace A288126.P17491216634780398766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024940 (A000217 n).toNat

end

end A288126.P17491216634780398766

/-! ## A288126.P7059506695573319836

`A024940(∑[n])`
-/

namespace A288126.P7059506695573319836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024940 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288126.P7059506695573319836

/-! ## A288126.P11676659646762699648

`Δ[A024940(C(n, 2))+a(n-1)]` with `a(0)=0`
-/

namespace A288126.P11676659646762699648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A024940 (Nat.choose n 2) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288126.P11676659646762699648

/-!
# A288129: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 425", based on the 5-celled von Neumann neighborhood.

The programs for A288129, the canonical program `A288129.P13028226010156660586` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288129 has offset 0).

The definition of A288129 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288129.P13028226010156660586

`xor(A077896(A053438(n)), A289768(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288129

/-- `xor(A077896(A053438(n)), A289768(n))` -/
def P13028226010156660586.Spec : Prop :=
  ∀ n, P13028226010156660586.a n = A288129 n

theorem P13028226010156660586.correct : P13028226010156660586.Spec := by
  intro n
  simp only [A288129]

end A288129

/-! ## A288129.P10542083413381178230

`xor(A077896(A266303(n)), A289768(n))`
-/

namespace A288129.P10542083413381178230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A266303 n).toNat) (A289768 n)

end

end A288129.P10542083413381178230

namespace A288129

/-- `xor(A077896(A266303(n)), A289768(n))` -/
def P10542083413381178230.Spec : Prop :=
  ∀ n, P10542083413381178230.a n = A288129 n

end A288129

/-! ## A288129.P15492906641170243253

`xor(A077896(A042963(1+n)), A289768(n))`
-/

namespace A288129.P15492906641170243253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A042963 (1 + n)).toNat) (A289768 n)

end

end A288129.P15492906641170243253

namespace A288129

/-- `xor(A077896(A042963(1+n)), A289768(n))` -/
def P15492906641170243253.Spec : Prop :=
  ∀ n, P15492906641170243253.a n = A288129 n

end A288129

/-! ## A288129.P14210781352020392155

`xor(A000035(n)*A126646(n), A289768(n))`
-/

namespace A288129.P14210781352020392155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 n * A126646 n) (A289768 n)

end

end A288129.P14210781352020392155

namespace A288129

/-- `xor(A000035(n)*A126646(n), A289768(n))` -/
def P14210781352020392155.Spec : Prop :=
  ∀ n, P14210781352020392155.a n = A288129 n

end A288129

/-!
# A288130: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 425", based on the 5-celled von Neumann neighborhood.

The programs for A288130, the canonical program `A288130.P13868285853343528695` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288130 has offset 0).

The definition of A288130 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288130.P13868285853343528695

`xor(A077896(A053438(n)), A289769(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288130

/-- `xor(A077896(A053438(n)), A289769(n))` -/
def P13868285853343528695.Spec : Prop :=
  ∀ n, P13868285853343528695.a n = A288130 n

theorem P13868285853343528695.correct : P13868285853343528695.Spec := by
  intro n
  simp only [A288130]

end A288130

/-! ## A288130.P9222068977497408420

`xor(A077896(A266303(n)), A289769(n))`
-/

namespace A288130.P9222068977497408420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A266303 n).toNat) (A289769 n)

end

end A288130.P9222068977497408420

namespace A288130

/-- `xor(A077896(A266303(n)), A289769(n))` -/
def P9222068977497408420.Spec : Prop :=
  ∀ n, P9222068977497408420.a n = A288130 n

end A288130

/-! ## A288130.P10645179279797897094

`A077896(A053438(n))+A033999(n)*A289769(n)`
-/

namespace A288130.P10645179279797897094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077896 (A053438 n).toNat + A033999 n * A289769 n

end

end A288130.P10645179279797897094

namespace A288130

/-- `A077896(A053438(n))+A033999(n)*A289769(n)` -/
def P10645179279797897094.Spec : Prop :=
  ∀ n, P10645179279797897094.a n = A288130 n

end A288130

/-! ## A288130.P8427847603859837177

`xor(A077896(A042963(n+1)), A289769(n))`
-/

namespace A288130.P8427847603859837177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A042963 (n + 1)).toNat) (A289769 n)

end

end A288130.P8427847603859837177

namespace A288130

/-- `xor(A077896(A042963(n+1)), A289769(n))` -/
def P8427847603859837177.Spec : Prop :=
  ∀ n, P8427847603859837177.a n = A288130 n

end A288130

/-! ## A288130.P15703647480283935143

`xor(A000035(n)*A126646(n), A289769(n))`
-/

namespace A288130.P15703647480283935143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 n * A126646 n) (A289769 n)

end

end A288130.P15703647480283935143

namespace A288130

/-- `xor(A000035(n)*A126646(n), A289769(n))` -/
def P15703647480283935143.Spec : Prop :=
  ∀ n, P15703647480283935143.a n = A288130 n

end A288130

/-!
# A288131: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 427", based on the 5-celled von Neumann neighborhood.

The programs for A288131, there is no canonical definition to state claims against.
-/

/-! ## A288131.P2562581846209404488

`A007088(A288137(n))`
-/

namespace A288131.P2562581846209404488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288137 n).toNat

end

end A288131.P2562581846209404488

/-! ## A288131.P14585963446744523146

`A185544(2*A288137(n))`
-/

namespace A288131.P14585963446744523146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288137 n).toNat

end

end A288131.P14585963446744523146

/-! ## A288131.P4113675951870396410

`or(A094026(A288546(n+7)), A288588(n))`
-/

namespace A288131.P4113675951870396410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A094026 (A288546 (n + 7)).toNat) (A288588 n)

end

end A288131.P4113675951870396410

/-!
# A288132: Fixed point of the mapping 00->0010, 1->11, starting with 00.

The programs for A288132, the canonical program `A288132.P3271536657450335669` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288132 has offset 1).

The definition of A288132 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288132.P8829125738733349199

`char[∑[1+char[2^n-1]]]`
-/

namespace A288132.P8829125738733349199
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (if ∃ j, f3 j = (n : ℤ) then 1 else 0)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288132.P8829125738733349199

namespace A288132

/-- `char[∑[1+char[2^n-1]]]` -/
def P8829125738733349199.Spec : Prop :=
  ∀ n, (P8829125738733349199.a n : ℤ) = A288132 (n + 1)

end A288132

/-! ## A288132.P14187277863864942995

`Δ[fp[log2(n+2)+n+2]]`
-/

namespace A288132.P14187277863864942995
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (n + 2 : ℝ) + (n + 2 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288132.P14187277863864942995

namespace A288132

/-- `Δ[fp[log2(n+2)+n+2]]` -/
def P14187277863864942995.Spec : Prop :=
  ∀ n, P14187277863864942995.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P4968789019928096461

`1-a(2-char[comp[2^n+n]])` with `a(0)=0, a(1)=0`
-/

namespace A288132.P4968789019928096461
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  1 - a (2 - (if ∃ j, f1 j = n then 1 else 0))

end

end A288132.P4968789019928096461

namespace A288132

/-- `1-a(2-char[comp[2^n+n]])` -/
def P4968789019928096461.Spec : Prop :=
  ∀ n, P4968789019928096461.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P15575995816342320631

`3%A319956(n)`
-/

namespace A288132.P15575995816342320631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (A319956 n)

end

end A288132.P15575995816342320631

namespace A288132

/-- `3%A319956(n)` -/
def P15575995816342320631.Spec : Prop :=
  ∀ n, P15575995816342320631.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P17983721093570370039

`1-char[A052968(n)-2]`
-/

namespace A288132.P17983721093570370039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052968 n - 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288132.P17983721093570370039

namespace A288132

/-- `1-char[A052968(n)-2]` -/
def P17983721093570370039.Spec : Prop :=
  ∀ n, P17983721093570370039.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P3271536657450335669

`a(A004001(n-1))` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288132

/-- `a(A004001(n-1))` -/
def P3271536657450335669.Spec : Prop :=
  ∀ n, (P3271536657450335669.a n : ℤ) = A288132 (n + 1)

theorem P3271536657450335669.correct : P3271536657450335669.Spec := by
  intro n
  simp only [A288132, Nat.add_sub_cancel]

end A288132

/-! ## A288132.P14380633223540471245

`1-char[A288382(n+1)-2]`
-/

namespace A288132.P14380633223540471245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288382 (n + 1) - 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288132.P14380633223540471245

namespace A288132

/-- `1-char[A288382(n+1)-2]` -/
def P14380633223540471245.Spec : Prop :=
  ∀ n, P14380633223540471245.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P16323479280282370226

`1-char[A011782(n)-1+n]`
-/

namespace A288132.P16323479280282370226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - 1 + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288132.P16323479280282370226

namespace A288132

/-- `1-char[A011782(n)-1+n]` -/
def P16323479280282370226.Spec : Prop :=
  ∀ n, P16323479280282370226.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P11410148676549312470

`A288381(2+n)`
-/

namespace A288132.P11410148676549312470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288381 (2 + n)

end

end A288132.P11410148676549312470

namespace A288132

/-- `A288381(2+n)` -/
def P11410148676549312470.Spec : Prop :=
  ∀ n, P11410148676549312470.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P10683165404169968355

`A103354(n+1)+A127419(n)-A127419(n+1)`
-/

namespace A288132.P10683165404169968355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103354 (n + 1) + (A127419 n - A127419 (n + 1))

end

end A288132.P10683165404169968355

namespace A288132

/-- `A103354(n+1)+A127419(n)-A127419(n+1)` -/
def P10683165404169968355.Spec : Prop :=
  ∀ n, P10683165404169968355.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P12010330120389247479

`Δ[Δ[A127419(n)]]`
-/

namespace A288132.P12010330120389247479
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127419 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288132.P12010330120389247479

namespace A288132

/-- `Δ[Δ[A127419(n)]]` -/
def P12010330120389247479.Spec : Prop :=
  ∀ n, P12010330120389247479.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P8640500375912115887

`val(A319956(n), A020639(A028815(n)))`
-/

namespace A288132.P8640500375912115887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A319956 n).toNat (A020639 (A028815 n).toNat).toNat

end

end A288132.P8640500375912115887

namespace A288132

/-- `val(A319956(n), A020639(A028815(n)))` -/
def P8640500375912115887.Spec : Prop :=
  ∀ n, (P8640500375912115887.a n : ℤ) = A288132 (n + 1)

end A288132

/-! ## A288132.P13141670081001675133

`p?[A080940(n+1)+2]-2`
-/

namespace A288132.P13141670081001675133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A288132.P13141670081001675133

namespace A288132

/-- `p?[A080940(n+1)+2]-2` -/
def P13141670081001675133.Spec : Prop :=
  ∀ n, P13141670081001675133.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P13890057845934878783

`filter[A080940(n+1), A010054(#)]`
-/

namespace A288132.P13890057845934878783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010054 (f1 j).toNat = 1) n)

end

end A288132.P13890057845934878783

namespace A288132

/-- `filter[A080940(n+1), A010054(#)]` -/
def P13890057845934878783.Spec : Prop :=
  ∀ n, P13890057845934878783.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P17668878779112085712

`filter[A080940(n+1), A036987(#)]`
-/

namespace A288132.P17668878779112085712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A036987 (f1 j).toNat = 1) n)

end

end A288132.P17668878779112085712

namespace A288132

/-- `filter[A080940(n+1), A036987(#)]` -/
def P17668878779112085712.Spec : Prop :=
  ∀ n, P17668878779112085712.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P2607095324864606430

`filter[A080940(n+1), A039982(#)]`
-/

namespace A288132.P2607095324864606430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A288132.P2607095324864606430

namespace A288132

/-- `filter[A080940(n+1), A039982(#)]` -/
def P2607095324864606430.Spec : Prop :=
  ∀ n, P2607095324864606430.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P9921671613991567740

`filter[A080940(n+1), A058840(#)]`
-/

namespace A288132.P9921671613991567740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A058840 (f1 j).toNat = 1) n)

end

end A288132.P9921671613991567740

namespace A288132

/-- `filter[A080940(n+1), A058840(#)]` -/
def P9921671613991567740.Spec : Prop :=
  ∀ n, P9921671613991567740.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P11449233734231599058

`filter[A080940(n+1), A093719(#)]`
-/

namespace A288132.P11449233734231599058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A288132.P11449233734231599058

namespace A288132

/-- `filter[A080940(n+1), A093719(#)]` -/
def P11449233734231599058.Spec : Prop :=
  ∀ n, P11449233734231599058.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P11789150312885485027

`filter[A080940(n+1), A117964(#)]`
-/

namespace A288132.P11789150312885485027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117964 (f1 j).toNat = 1) n)

end

end A288132.P11789150312885485027

namespace A288132

/-- `filter[A080940(n+1), A117964(#)]` -/
def P11789150312885485027.Spec : Prop :=
  ∀ n, P11789150312885485027.a n = A288132 (n + 1)

end A288132

/-! ## A288132.P1889140419617523601

`filter[A080940(n+1), A147612(#)]`
-/

namespace A288132.P1889140419617523601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A147612 (f1 j).toNat = 1) n)

end

end A288132.P1889140419617523601

namespace A288132

/-- `filter[A080940(n+1), A147612(#)]` -/
def P1889140419617523601.Spec : Prop :=
  ∀ n, P1889140419617523601.a n = A288132 (n + 1)

end A288132

/-!
# A288133: Positions of 0 in A288132; complement of A288134.

The programs for A288133, the canonical program `A288133.P12666005357023643845` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288133 has offset 1).

The definition of A288133 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288133.P12146805097926566775

`ogf((1-2x+x^2-x^3)/(1-4x+5x^2-2x^3))`
-/

namespace A288133.P12146805097926566775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, -1] [1, -4, 5, -2] n

end

end A288133.P12146805097926566775

namespace A288133

/-- `ogf((1-2x+x^2-x^3)/(1-4x+5x^2-2x^3))` -/
def P12146805097926566775.Spec : Prop :=
  ∀ n, P12146805097926566775.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P1048909912668993397

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A288133.P1048909912668993397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 7] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A288133.P1048909912668993397

namespace A288133

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P1048909912668993397.Spec : Prop :=
  ∀ n, P1048909912668993397.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P12666005357023643845

`ceil(2^(n-1)+n)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288133

/-- `ceil(2^(n-1)+n)` -/
def P12666005357023643845.Spec : Prop :=
  ∀ n, P12666005357023643845.a n = A288133 (n + 1)

theorem P12666005357023643845.correct : P12666005357023643845.Spec := by
  intro n
  simp only [A288133, Nat.add_sub_cancel]

end A288133

/-! ## A288133.P13146326868727515886

`2^row(C(n, 2))+n`
-/

namespace A288133.P13146326868727515886
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow (Nat.choose n 2) + n

end

end A288133.P13146326868727515886

namespace A288133

/-- `2^row(C(n, 2))+n` -/
def P13146326868727515886.Spec : Prop :=
  ∀ n, (P13146326868727515886.a n : ℤ) = A288133 (n + 1)

end A288133

/-! ## A288133.P15611046178584359763

`round(2^xor(-1, -n))+n`
-/

namespace A288133.P15611046178584359763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ (Int.xor (-1) (-(n : ℤ)) : ℤ)) + (n : ℤ)

end

end A288133.P15611046178584359763

namespace A288133

/-- `round(2^xor(-1, -n))+n` -/
def P15611046178584359763.Spec : Prop :=
  ∀ n, P15611046178584359763.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P10769869459382418514

`round(2^(n-1)+row(∑[n]))`
-/

namespace A288133.P10769869459382418514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ))

end

end A288133.P10769869459382418514

namespace A288133

/-- `round(2^(n-1)+row(∑[n]))` -/
def P10769869459382418514.Spec : Prop :=
  ∀ n, P10769869459382418514.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P7426541506504072937

`∑{#}[n, C(2, #)!^(n-1)]`
-/

namespace A288133.P7426541506504072937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (Nat.choose 2 k) : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A288133.P7426541506504072937

namespace A288133

/-- `∑{#}[n, C(2, #)!^(n-1)]` -/
def P7426541506504072937.Spec : Prop :=
  ∀ n, P7426541506504072937.a n = (A288133 (n + 1) : ℚ)

end A288133

/-! ## A288133.P18082783062327963079

`∑[ogf((1-2x+x^2-x^3)/(1-3x+2x^2))]`
-/

namespace A288133.P18082783062327963079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, -1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288133.P18082783062327963079

namespace A288133

/-- `∑[ogf((1-2x+x^2-x^3)/(1-3x+2x^2))]` -/
def P18082783062327963079.Spec : Prop :=
  ∀ n, P18082783062327963079.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P17126683181373538323

`2^((n-1)%(n+1))+n`
-/

namespace A288133.P17126683181373538323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) : ℤ) + (n : ℚ)

end

end A288133.P17126683181373538323

namespace A288133

/-- `2^((n-1)%(n+1))+n` -/
def P17126683181373538323.Spec : Prop :=
  ∀ n, P17126683181373538323.a n = (A288133 (n + 1) : ℚ)

end A288133

/-! ## A288133.P10649619810866490753

`∑[2*a(n-1)-1]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A288133.P10649619810866490753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  2 * f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288133.P10649619810866490753

namespace A288133

/-- `∑[2*a(n-1)-1]` -/
def P10649619810866490753.Spec : Prop :=
  ∀ n, P10649619810866490753.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P12733821437428232636

`2*(a(n-1)+1)-n` with `a(0)=1, a(1)=2`
-/

namespace A288133.P12733821437428232636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (a (n - 1) + 1) - (n : ℤ)

end

end A288133.P12733821437428232636

namespace A288133

/-- `2*(a(n-1)+1)-n` -/
def P12733821437428232636.Spec : Prop :=
  ∀ n, P12733821437428232636.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P17453048361611329120

`2*a(n-1)-(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A288133.P17453048361611329120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) - ((n : ℤ) - 2)

end

end A288133.P17453048361611329120

namespace A288133

/-- `2*a(n-1)-(n-2)` -/
def P17453048361611329120.Spec : Prop :=
  ∀ n, P17453048361611329120.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P9211728854297198948

`round(gcd(2, 2*n)^(n-1)+n)`
-/

namespace A288133.P9211728854297198948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.gcd 2 (2 * n) : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n : ℚ))

end

end A288133.P9211728854297198948

namespace A288133

/-- `round(gcd(2, 2*n)^(n-1)+n)` -/
def P9211728854297198948.Spec : Prop :=
  ∀ n, P9211728854297198948.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P1373444575389128859

`lcm(2, a(n-1)-n)+n+2` with `a(0)=1, a(1)=2`
-/

namespace A288133.P1373444575389128859
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.lcm 2 ((a (n - 1) : ℤ) - (n : ℤ)) + (n + 2)

end

end A288133.P1373444575389128859

namespace A288133

/-- `lcm(2, a(n-1)-n)+n+2` -/
def P1373444575389128859.Spec : Prop :=
  ∀ n, (P1373444575389128859.a n : ℤ) = A288133 (n + 1)

end A288133

/-! ## A288133.P17167619168997926685

`∑[a(n-1)+a(n-1)-1]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A288133.P17167619168997926685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288133.P17167619168997926685

namespace A288133

/-- `∑[a(n-1)+a(n-1)-1]` -/
def P17167619168997926685.Spec : Prop :=
  ∀ n, P17167619168997926685.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P9321284257118408235

`∑[a(n-1)-(1-a(n-1))]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A288133.P9321284257118408235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288133.P9321284257118408235

namespace A288133

/-- `∑[a(n-1)-(1-a(n-1))]` -/
def P9321284257118408235.Spec : Prop :=
  ∀ n, P9321284257118408235.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P12669712629935868374

`a(n-1)+a(n-1)+2-n` with `a(0)=1, a(1)=2`
-/

namespace A288133.P12669712629935868374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + (2 - (n : ℤ)))

end

end A288133.P12669712629935868374

namespace A288133

/-- `a(n-1)+a(n-1)+2-n` -/
def P12669712629935868374.Spec : Prop :=
  ∀ n, P12669712629935868374.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P12270538903846362892

`2-(n-a(n-1)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A288133.P12270538903846362892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 - ((n : ℤ) - a (n - 1) - a (n - 1))

end

end A288133.P12270538903846362892

namespace A288133

/-- `2-(n-a(n-1)-a(n-1))` -/
def P12270538903846362892.Spec : Prop :=
  ∀ n, P12270538903846362892.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P12598464508067871671

`A052968(n)-1`
-/

namespace A288133.P12598464508067871671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052968 n - 1

end

end A288133.P12598464508067871671

namespace A288133

/-- `A052968(n)-1` -/
def P12598464508067871671.Spec : Prop :=
  ∀ n, P12598464508067871671.a n = A288133 (n + 1)

end A288133

/-! ## A288133.P15735442891018114689

`n+A011782(n)`
-/

namespace A288133.P15735442891018114689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A011782 n

end

end A288133.P15735442891018114689

namespace A288133

/-- `n+A011782(n)` -/
def P15735442891018114689.Spec : Prop :=
  ∀ n, P15735442891018114689.a n = A288133 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15735442891018114689.correct : P15735442891018114689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288133] [A288133.P15735442891018114689.a, A288133.P12666005357023643845.a] [A011782, A011782.P7461078519819856082.a]

end A288133

/-!
# A288134: Positions of 1 in A288132; complement of A288133.

The programs for A288134, the canonical program `A288134.P5335984018025484201` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288134 has offset 1).

The definition of A288134 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288134.P1856738059009965280

`floor(log2(1+n)+n+3)`
-/

namespace A288134.P1856738059009965280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (1 + n : ℝ) + (n + 3 : ℝ)⌋

end

end A288134.P1856738059009965280

namespace A288134

/-- `floor(log2(1+n)+n+3)` -/
def P1856738059009965280.Spec : Prop :=
  ∀ n, P1856738059009965280.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P5335984018025484201

`∑[ceil(3/∏{p}[1+n, #])]`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288134

/-- `∑[ceil(3/∏{p}[1+n, #])]` -/
def P5335984018025484201.Spec : Prop :=
  ∀ n, P5335984018025484201.a n = A288134 (n + 1)

theorem P5335984018025484201.correct : P5335984018025484201.Spec := by
  intro n
  simp only [A288134, Nat.add_sub_cancel]

end A288134

/-! ## A288134.P9389205145052089338

`fp[∑[2^n]]+n+3`
-/

namespace A288134.P9389205145052089338
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + (n + 3)

end

end A288134.P9389205145052089338

namespace A288134

/-- `fp[∑[2^n]]+n+3` -/
def P9389205145052089338.Spec : Prop :=
  ∀ n, (P9389205145052089338.a n : ℤ) = A288134 (n + 1)

end A288134

/-! ## A288134.P18061323937623592557

`comp[or(2^n, n)-1]+2`
-/

namespace A288134.P18061323937623592557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (2 ^ n) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A288134.P18061323937623592557

namespace A288134

/-- `comp[or(2^n, n)-1]+2` -/
def P18061323937623592557.Spec : Prop :=
  ∀ n, (P18061323937623592557.a n : ℤ) = A288134 (n + 1)

end A288134

/-! ## A288134.P16633581485307965569

`∑[1+C(2, ∏{p}[n+1, #])]`
-/

namespace A288134.P16633581485307965569
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose 2 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288134.P16633581485307965569

namespace A288134

/-- `∑[1+C(2, ∏{p}[n+1, #])]` -/
def P16633581485307965569.Spec : Prop :=
  ∀ n, (P16633581485307965569.a n : ℤ) = A288134 (n + 1)

end A288134

/-! ## A288134.P6546486581744838751

`ceil(n+2-log2(acot(n+1)))`
-/

namespace A288134.P6546486581744838751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 2 : ℝ) - Real.logb 2 (SequenceMachineLib.acot (n + 1 : ℝ))⌉

end

end A288134.P6546486581744838751

namespace A288134

/-- `ceil(n+2-log2(acot(n+1)))` -/
def P6546486581744838751.Spec : Prop :=
  ∀ n, P6546486581744838751.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P16007689116566329456

`∑[round(ratio[or(n, 2*n+1)])]`
-/

namespace A288134.P16007689116566329456
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f2 (n + 1) : ℚ) / (f2 n : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288134.P16007689116566329456

namespace A288134

/-- `∑[round(ratio[or(n, 2*n+1)])]` -/
def P16007689116566329456.Spec : Prop :=
  ∀ n, P16007689116566329456.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P12435911608585880829

`∑[C(2, and(n, n+1)²)]+n+2`
-/

namespace A288134.P12435911608585880829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (Nat.land n (n + 1) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 2)

end

end A288134.P12435911608585880829

namespace A288134

/-- `∑[C(2, and(n, n+1)²)]+n+2` -/
def P12435911608585880829.Spec : Prop :=
  ∀ n, (P12435911608585880829.a n : ℤ) = A288134 (n + 1)

end A288134

/-! ## A288134.P14035064747301085805

`∑[C(and(n, 2*n+1), n)]+n+2`
-/

namespace A288134.P14035064747301085805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land n (2 * n + 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 2)

end

end A288134.P14035064747301085805

namespace A288134

/-- `∑[C(and(n, 2*n+1), n)]+n+2` -/
def P14035064747301085805.Spec : Prop :=
  ∀ n, (P14035064747301085805.a n : ℤ) = A288134 (n + 1)

end A288134

/-! ## A288134.P17547530216295888619

`∑[floor((and(n, 2*n)+n+3)/(n+1))]`
-/

namespace A288134.P17547530216295888619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.land n (2 * n) + (n + 3) : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288134.P17547530216295888619

namespace A288134

/-- `∑[floor((and(n, 2*n)+n+3)/(n+1))]` -/
def P17547530216295888619.Spec : Prop :=
  ∀ n, P17547530216295888619.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P13828800199979223500

`comp[A052944(n)]+2`
-/

namespace A288134.P13828800199979223500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052944 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A288134.P13828800199979223500

namespace A288134

/-- `comp[A052944(n)]+2` -/
def P13828800199979223500.Spec : Prop :=
  ∀ n, (P13828800199979223500.a n : ℤ) = A288134 (n + 1)

end A288134

/-! ## A288134.P11716762006706793112

`A080804(n+1)+2`
-/

namespace A288134.P11716762006706793112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080804 (n + 1) + 2

end

end A288134.P11716762006706793112

namespace A288134

/-- `A080804(n+1)+2` -/
def P11716762006706793112.Spec : Prop :=
  ∀ n, P11716762006706793112.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P17999651454080791140

`A288383(n+1)-1`
-/

namespace A288134.P17999651454080791140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288383 (n + 1) - 1

end

end A288134.P17999651454080791140

namespace A288134

/-- `A288383(n+1)-1` -/
def P17999651454080791140.Spec : Prop :=
  ∀ n, P17999651454080791140.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P4570603304573901815

`∑[abs(A286299(n))]+2`
-/

namespace A288134.P4570603304573901815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A286299 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A288134.P4570603304573901815

namespace A288134

/-- `∑[abs(A286299(n))]+2` -/
def P4570603304573901815.Spec : Prop :=
  ∀ n, P4570603304573901815.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P13813744559766574474

`∑[A036987(n)+1]+1`
-/

namespace A288134.P13813744559766574474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A288134.P13813744559766574474

namespace A288134

/-- `∑[A036987(n)+1]+1` -/
def P13813744559766574474.Spec : Prop :=
  ∀ n, P13813744559766574474.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P8314699501833631860

`∑[A297382(n+1)]+1`
-/

namespace A288134.P8314699501833631860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297382 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A288134.P8314699501833631860

namespace A288134

/-- `∑[A297382(n+1)]+1` -/
def P8314699501833631860.Spec : Prop :=
  ∀ n, P8314699501833631860.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P4984061716979433113

`∑[3-A201219(n+1)]`
-/

namespace A288134.P4984061716979433113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A201219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288134.P4984061716979433113

namespace A288134

/-- `∑[3-A201219(n+1)]` -/
def P4984061716979433113.Spec : Prop :=
  ∀ n, P4984061716979433113.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P10447097186777925833

`Δ[A123753(n)]+n+1`
-/

namespace A288134.P10447097186777925833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 1 : ℤ)

end

end A288134.P10447097186777925833

namespace A288134

/-- `Δ[A123753(n)]+n+1` -/
def P10447097186777925833.Spec : Prop :=
  ∀ n, P10447097186777925833.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P12253786475831949143

`A113473(n+1)+2+n`
-/

namespace A288134.P12253786475831949143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (n + 1) + 2 + (n : ℤ)

end

end A288134.P12253786475831949143

namespace A288134

/-- `A113473(n+1)+2+n` -/
def P12253786475831949143.Spec : Prop :=
  ∀ n, P12253786475831949143.a n = A288134 (n + 1)

end A288134

/-! ## A288134.P13058469230864606373

`A000523(n+1)+3+n`
-/

namespace A288134.P13058469230864606373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) + 3 + (n : ℤ)

end

end A288134.P13058469230864606373

namespace A288134

/-- `A000523(n+1)+3+n` -/
def P13058469230864606373.Spec : Prop :=
  ∀ n, P13058469230864606373.a n = A288134 (n + 1)

end A288134

/-!
# A288135: Coefficients of 1/(Sum_{k>=0} [(k+1)*r]*(-x)^k), where r = sqrt(7/3) and [ ] = floor.

The programs for A288135, there is no canonical definition to state claims against.
-/

/-! ## A288135.P3163373927453107276

`A008683(a(n-1))+2*a(n-1)` with `a(0)=1`
-/

namespace A288135.P3163373927453107276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008683 (a (n - 1)).toNat + 2 * a (n - 1)

end

end A288135.P3163373927453107276

/-! ## A288135.P4461985892578561632

`A355689(a(n-1))+2*a(n-1)` with `a(0)=1`
-/

namespace A288135.P4461985892578561632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A355689 (a (n - 1)).toNat + 2 * a (n - 1)

end

end A288135.P4461985892578561632

/-! ## A288135.P3736845423612428744

`2*a(n-1)-A207735(3^floor(n/2))` with `a(0)=1`
-/

namespace A288135.P3736845423612428744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - A207735 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat

end

end A288135.P3736845423612428744

/-! ## A288135.P15633185268788936807

`gcd(A289132(3*n+2)², A279634(n))`
-/

namespace A288135.P15633185268788936807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A289132 (3 * n + 2) ^ 2) (A279634 n)

end

end A288135.P15633185268788936807

/-! ## A288135.P5136326085174878135

`A160595(A098011(n+1))+and(-2, 2^n)`
-/

namespace A288135.P5136326085174878135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160595 (A098011 (n + 1)).toNat + Int.land (-2) (2 ^ n : ℤ)

end

end A288135.P5136326085174878135

/-!
# A288136: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 427", based on the 5-celled von Neumann neighborhood.

The programs for A288136, there is no canonical definition to state claims against.
-/

/-! ## A288136.P16319169971397967236

`A007088(A288138(n))`
-/

namespace A288136.P16319169971397967236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288138 n).toNat

end

end A288136.P16319169971397967236

/-! ## A288136.P2544153557893436849

`A185544(2*A288138(n))`
-/

namespace A288136.P2544153557893436849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288138 n).toNat

end

end A288136.P2544153557893436849

/-! ## A288136.P12754145491765977906

`A288589(A004891(n+1))`
-/

namespace A288136.P12754145491765977906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288589 (A004891 (n + 1)).toNat

end

end A288136.P12754145491765977906

/-!
# A288137: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 427", based on the 5-celled von Neumann neighborhood.

The programs for A288137, the canonical program `A288137.P3290766282469466109` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288137 has offset 0).

The definition of A288137 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288137.P3290766282469466109

`ogf((1+3x-x^2+x^3-12x^4-4x^5-12x^6)/(1-4x^2-x^3-4x^4+4x^5+16x^6+4x^7-16x^9))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288137

/-- `ogf((1+3x-x^2+x^3-12x^4-4x^5-12x^6)/(1-4x^2-x^3-4x^4+4x^5+16x^6+4x^7-16x^9))` -/
def P3290766282469466109.Spec : Prop :=
  ∀ n, P3290766282469466109.a n = A288137 n

theorem P3290766282469466109.correct : P3290766282469466109.Spec := by
  intro n
  simp only [A288137]

end A288137

/-! ## A288137.P9657152388331253592

`or(Δ[A328085(n+1)], A288590(n))`
-/

namespace A288137.P9657152388331253592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A288590 n)

end

end A288137.P9657152388331253592

namespace A288137

/-- `or(Δ[A328085(n+1)], A288590(n))` -/
def P9657152388331253592.Spec : Prop :=
  ∀ n, P9657152388331253592.a n = A288137 n

end A288137

/-! ## A288137.P4367854719816734270

`or(A025437(A263986(n)), A288590(n))`
-/

namespace A288137.P4367854719816734270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025437 (A263986 n).toNat) (A288590 n)

end

end A288137.P4367854719816734270

namespace A288137

/-- `or(A025437(A263986(n)), A288590(n))` -/
def P4367854719816734270.Spec : Prop :=
  ∀ n, P4367854719816734270.a n = A288137 n

end A288137

/-! ## A288137.P9256615497714138412

`or(A000005(A292096(n)), A288334(n))`
-/

namespace A288137.P9256615497714138412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000005 (A292096 n).toNat) (A288334 n)

end

end A288137.P9256615497714138412

namespace A288137

/-- `or(A000005(A292096(n)), A288334(n))` -/
def P9256615497714138412.Spec : Prop :=
  ∀ n, P9256615497714138412.a n = A288137 n

end A288137

/-! ## A288137.P5773190228325294584

`or(A136167(A288331(n)), A288334(n))`
-/

namespace A288137.P5773190228325294584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A136167 (A288331 n).toNat) (A288334 n)

end

end A288137.P5773190228325294584

namespace A288137

/-- `or(A136167(A288331(n)), A288334(n))` -/
def P5773190228325294584.Spec : Prop :=
  ∀ n, P5773190228325294584.a n = A288137 n

end A288137

/-!
# A288138: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 427", based on the 5-celled von Neumann neighborhood.

The programs for A288138, the canonical program `A288138.P13696039644050648725` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288138 has offset 0).

The definition of A288138 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288138.P13696039644050648725

`ogf((1+3x+5x^2-4x^3-6x^4+4x^5-24x^6)/(1-x^2-8x^3-4x^4+8x^5+4x^6+32x^7-32x^9))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288138

/-- `ogf((1+3x+5x^2-4x^3-6x^4+4x^5-24x^6)/(1-x^2-8x^3-4x^4+8x^5+4x^6+32x^7-32x^9))` -/
def P13696039644050648725.Spec : Prop :=
  ∀ n, P13696039644050648725.a n = A288138 n

theorem P13696039644050648725.correct : P13696039644050648725.Spec := by
  intro n
  simp only [A288138]

end A288138

/-! ## A288138.P11040485831374584712

`or(A162510(A003946(n)), A287851(n))`
-/

namespace A288138.P11040485831374584712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A162510 (A003946 n).toNat) (A287851 n)

end

end A288138.P11040485831374584712

namespace A288138

/-- `or(A162510(A003946(n)), A287851(n))` -/
def P11040485831374584712.Spec : Prop :=
  ∀ n, P11040485831374584712.a n = A288138 n

end A288138

/-! ## A288138.P871460284331048734

`or(A275727(A000142(n)), A287851(n))`
-/

namespace A288138.P871460284331048734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A275727 (A000142 n).toNat) (A287851 n)

end

end A288138.P871460284331048734

namespace A288138

/-- `or(A275727(A000142(n)), A287851(n))` -/
def P871460284331048734.Spec : Prop :=
  ∀ n, P871460284331048734.a n = A288138 n

end A288138

/-! ## A288138.P3573477853483827774

`or(A002487(A178975(n+1)), A288591(n))`
-/

namespace A288138.P3573477853483827774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002487 (A178975 (n + 1)).toNat) (A288591 n)

end

end A288138.P3573477853483827774

namespace A288138

/-- `or(A002487(A178975(n+1)), A288591(n))` -/
def P3573477853483827774.Spec : Prop :=
  ∀ n, P3573477853483827774.a n = A288138 n

end A288138

/-! ## A288138.P14649198851265587970

`or(A132466(A059405(n+1)), A288591(n))`
-/

namespace A288138.P14649198851265587970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A132466 (A059405 (n + 1)).toNat) (A288591 n)

end

end A288138.P14649198851265587970

namespace A288138

/-- `or(A132466(A059405(n+1)), A288591(n))` -/
def P14649198851265587970.Spec : Prop :=
  ∀ n, P14649198851265587970.a n = A288138 n

end A288138

/-!
# A288139: Lexicographically earliest sequence of distinct positive terms such that the sum of two consecutive terms has Hamming weight <= 4.

The programs for A288139, there is no canonical definition to state claims against.
-/

/-! ## A288139.P11773660079456469426

`Δ[A166240(A306548(n)+2)+∑[n]]`
-/

namespace A288139.P11773660079456469426
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166240 (A306548 n + 2).toNat + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288139.P11773660079456469426

/-! ## A288139.P7500741480565636153

`A000027(n+1)+Δ[A166240(A306548(n)+2)]`
-/

namespace A288139.P7500741480565636153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166240 (A306548 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + (f1 (n + 1) - f1 n)

end

end A288139.P7500741480565636153

/-! ## A288139.P2761123374987766600

`Δ[A166240(A306548(n)+2)]-A001478(n+1)`
-/

namespace A288139.P2761123374987766600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166240 (A306548 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001478 (n + 1)

end

end A288139.P2761123374987766600

/-! ## A288139.P3533421427784494944

`xor(n+1, A185284(A323647(n+1)))`
-/

namespace A288139.P3533421427784494944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A185284 (A323647 (n + 1)).toNat)

end

end A288139.P3533421427784494944

/-! ## A288139.P8953978175750449791

`Δ[A025466(A321223(3*n+4)+A028421(n))]+1+n`
-/

namespace A288139.P8953978175750449791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025466 (A321223 (3 * n + 4) + A028421 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1 + (n : ℤ)

end

end A288139.P8953978175750449791

/-!
# A288141: Number of Dyck paths of semilength n such that the number of peaks is strongly decreasing from lower to higher levels.

The programs for A288141, there is no canonical definition to state claims against.
-/

/-! ## A288141.P7886167244221302162

`A055169(A148942(n))`
-/

namespace A288141.P7886167244221302162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055169 (A148942 n).toNat

end

end A288141.P7886167244221302162

/-! ## A288141.P9907937368808073666

`A066635(A148872(n))`
-/

namespace A288141.P9907937368808073666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066635 (A148872 n).toNat

end

end A288141.P9907937368808073666

/-! ## A288141.P14668540967829971010

`A329129(A362596(n))`
-/

namespace A288141.P14668540967829971010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329129 (A362596 n).toNat

end

end A288141.P14668540967829971010

/-! ## A288141.P5062471452218585561

`A121818(A324764(n+1))`
-/

namespace A288141.P5062471452218585561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121818 (A324764 (n + 1)).toNat

end

end A288141.P5062471452218585561

/-! ## A288141.P168650003163986694

`A154957(A001047(n))+A136401(n)`
-/

namespace A288141.P168650003163986694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154957 (A001047 n).toNat + A136401 n

end

end A288141.P168650003163986694

/-!
# A288143: Expansion of x * phi(x) * phi(x^3)^2 * f(x, x^5)^3 in powers of x where phi() is a Ramanujan theta function and f(, ) is Ramanujan's general theta function.

The programs for A288143, the canonical program `A288143.P10004612521345683866` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288143 has offset 1).

The definition of A288143 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A214262, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A288143.P10004612521345683866

`(-1)^n*A214262(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288143

/-- `(-1)^n*A214262(n+1)` -/
def P10004612521345683866.Spec : Prop :=
  ∀ n, P10004612521345683866.a n = A288143 (n + 1)

theorem P10004612521345683866.correct : P10004612521345683866.Spec := by
  intro n
  simp only [A288143, Nat.add_sub_cancel]

end A288143

/-! ## A288143.P1126420328319303870

`abs(A214262(n+1))`
-/

namespace A288143.P1126420328319303870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A214262 (n + 1)|

end

end A288143.P1126420328319303870

namespace A288143

/-- `abs(A214262(n+1))` -/
def P1126420328319303870.Spec : Prop :=
  ∀ n, P1126420328319303870.a n = A288143 (n + 1)

end A288143

/-! ## A288143.P11911019379398813760

`A214262(n+1)*A033999(n)`
-/

namespace A288143.P11911019379398813760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214262 (n + 1) * A033999 n

end

end A288143.P11911019379398813760

namespace A288143

/-- `A214262(n+1)*A033999(n)` -/
def P11911019379398813760.Spec : Prop :=
  ∀ n, P11911019379398813760.a n = A288143 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11911019379398813760.correct : P11911019379398813760.Spec := by
  intro n
  simp only [A288143, Nat.add_sub_cancel, A288143.P11911019379398813760.a, A288143.P10004612521345683866.a, A033999, A033999.P17703899380244199787.a, A214262, A214262.P18387822921673765359.f1, A214262.P18387822921673765359.a, A049347, A049347.P9996747395155426839.a, A162395, A162395.P2555601170956106588.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288143

/-! ## A288143.P18318250893305219465

`A214262(1+n)/A033999(n)`
-/

namespace A288143.P18318250893305219465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A214262 (1 + n) : ℚ) / (A033999 n : ℚ)

end

end A288143.P18318250893305219465

namespace A288143

/-- `A214262(1+n)/A033999(n)` -/
def P18318250893305219465.Spec : Prop :=
  ∀ n, P18318250893305219465.a n = (A288143 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18318250893305219465.correct : P18318250893305219465.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288143] [A288143.P18318250893305219465.a, A288143.P10004612521345683866.a] [A033999, A033999.P17703899380244199787.a, A214262, A214262.P18387822921673765359.f1, A214262.P18387822921673765359.a, A049347, A049347.P9996747395155426839.a, A162395, A162395.P2555601170956106588.a]

end A288143

/-! ## A288143.P11716573294270924992

`gcd(A000038(n), A214262(n+1))`
-/

namespace A288143.P11716573294270924992
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A214262 (n + 1))

end

end A288143.P11716573294270924992

namespace A288143

/-- `gcd(A000038(n), A214262(n+1))` -/
def P11716573294270924992.Spec : Prop :=
  ∀ n, (P11716573294270924992.a n : ℤ) = A288143 (n + 1)

end A288143

/-! ## A288143.P15071687629299666541

`lcm(A020985(n), A214262(n+1))`
-/

namespace A288143.P15071687629299666541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A214262 (n + 1))

end

end A288143.P15071687629299666541

namespace A288143

/-- `lcm(A020985(n), A214262(n+1))` -/
def P15071687629299666541.Spec : Prop :=
  ∀ n, (P15071687629299666541.a n : ℤ) = A288143 (n + 1)

end A288143

/-! ## A288143.P10043090288935329073

`abs(∑{d}[n+1, A049347(#-1)*A162395((n+1)/#)])`
-/

namespace A288143.P10043090288935329073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f1 n), A049347 (d - 1) * A162395 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat|

end

end A288143.P10043090288935329073

namespace A288143

/-- `abs(∑{d}[n+1, A049347(#-1)*A162395((n+1)/#)])` -/
def P10043090288935329073.Spec : Prop :=
  ∀ n, P10043090288935329073.a n = A288143 (n + 1)

end A288143

/-! ## A288143.P9526007886247661756

`∑{d}[A214262(n+1), A000010(#)]`
-/

namespace A288143.P9526007886247661756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A288143.P9526007886247661756

namespace A288143

/-- `∑{d}[A214262(n+1), A000010(#)]` -/
def P9526007886247661756.Spec : Prop :=
  ∀ n, P9526007886247661756.a n = A288143 (n + 1)

end A288143

/-!
# A288144: Square roots of the deficiencies of the squares of A289274.

The programs for A288144, there is no canonical definition to state claims against.
-/

/-! ## A288144.P6762698259850993303

`A288145(lt[1, A288145(n+1)]+1)`
-/

namespace A288144.P6762698259850993303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288145 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288145 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A288144.P6762698259850993303

/-!
# A288145: Square roots of the deficiencies of the squares of A289275.

The programs for A288145, there is no canonical definition to state claims against.
-/

/-! ## A288145.P9756462969846342533

`A056609(∑[5*C(n, 2)]+n+n+2)`
-/

namespace A288145.P9756462969846342533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056609 (∑ j ∈ Finset.range (n + 1), f1 j + n + (n + 2))

end

end A288145.P9756462969846342533

/-! ## A288145.P8655870503811930540

`A319251(A266615(n))`
-/

namespace A288145.P8655870503811930540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319251 (A266615 n).toNat

end

end A288145.P8655870503811930540

/-! ## A288145.P9910913025253951542

`A147649(A014876(n+1))`
-/

namespace A288145.P9910913025253951542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147649 (A014876 (n + 1)).toNat

end

end A288145.P9910913025253951542

/-! ## A288145.P12190995137745151461

`A147457(A087647(n+1))`
-/

namespace A288145.P12190995137745151461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147457 (A087647 (n + 1)).toNat

end

end A288145.P12190995137745151461

/-! ## A288145.P12027319400163023198

`A060361(A366138(n+1))`
-/

namespace A288145.P12027319400163023198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060361 (A366138 (n + 1)).toNat

end

end A288145.P12027319400163023198

/-!
# A288147: Number of Dyck paths of semilength n such that the number of peaks is strongly increasing from lower to higher levels and no positive level is peakless.

The programs for A288147, there is no canonical definition to state claims against.
-/

/-! ## A288147.P11165073421188687494

`A132329(A369344(n))`
-/

namespace A288147.P11165073421188687494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132329 (A369344 n).toNat

end

end A288147.P11165073421188687494

/-! ## A288147.P11076367285152463788

`A289496(A088980(n²))`
-/

namespace A288147.P11076367285152463788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289496 (A088980 (n ^ 2)).toNat

end

end A288147.P11076367285152463788

/-! ## A288147.P16085876528234146104

`A318274(round(sqrt(n))*A351028(n))`
-/

namespace A288147.P16085876528234146104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318274 (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) * A351028 n).toNat

end

end A288147.P16085876528234146104

/-! ## A288147.P7630811968928301064

`A137734(A057356(n)*A306038(n))`
-/

namespace A288147.P7630811968928301064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137734 (A057356 n * A306038 n).toNat

end

end A288147.P7630811968928301064

/-! ## A288147.P17255081575219462972

`A336391(A329312(n+1)+A000899(n+1))`
-/

namespace A288147.P17255081575219462972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336391 (A329312 (n + 1) + A000899 (n + 1)).toNat

end

end A288147.P17255081575219462972

/-!
# A288149: Numbers k such that (68*10^k - 257)/9 is prime.

The programs for A288149, there is no canonical definition to state claims against.
-/

/-! ## A288149.P9160883201861522372

`A396756(A000108(n))+A000217(n)`
-/

namespace A288149.P9160883201861522372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396756 (A000108 n).toNat + A000217 n

end

end A288149.P9160883201861522372

/-! ## A288149.P16697442819632317064

`A161334(n)+A000035(A350276(n))`
-/

namespace A288149.P16697442819632317064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161334 n + A000035 (A350276 n).toNat

end

end A288149.P16697442819632317064

/-! ## A288149.P18418023703204891775

`A114730(A191119(n+1))+A000217(n)`
-/

namespace A288149.P18418023703204891775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114730 (A191119 (n + 1)).toNat + A000217 n

end

end A288149.P18418023703204891775

/-! ## A288149.P8978716842697902325

`A249870(A024916(n+1)-A324923(2*n+1))`
-/

namespace A288149.P8978716842697902325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249870 (A024916 (n + 1) - A324923 (2 * n + 1)).toNat

end

end A288149.P8978716842697902325

/-!
# A288150: Numbers k such that (25*10^k + 23)/3 is prime.

The programs for A288150, there is no canonical definition to state claims against.
-/

/-! ## A288150.P4071625137433820499

`A219276(n+2)+A100878(A003242(2*n+1))`
-/

namespace A288150.P4071625137433820499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219276 (n + 2) + A100878 (A003242 (2 * n + 1)).toNat

end

end A288150.P4071625137433820499

/-!
# A288153: Plumb pseudoprimes: odd composites that pass Colin Plumb's extended Euler criterion test.

The programs for A288153, there is no canonical definition to state claims against.
-/

/-! ## A288153.P18142323487365190514

`filter[A047713(n+3), A277674(#)]`
-/

namespace A288153.P18142323487365190514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047713 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A277674 (f1 j).toNat = 1) n)

end

end A288153.P18142323487365190514

/-!
# A288155: Numbers k such that k!6 + 12 is prime, where k!6 is the sextuple factorial number (A085158 ).

The programs for A288155, there is no canonical definition to state claims against.
-/

/-! ## A288155.P18175387735553029175

`eq[A007318(A036860(n+1)), ∏{p}[n, 3%#-2]]`
-/

namespace A288155.P18175387735553029175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A036860 (n + 1)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (((3 % p : ℕ) : ℤ) - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288155.P18175387735553029175

/-! ## A288155.P1152930294245977574

`eq[A007318(A036860(n+1)), A100051(n)]`
-/

namespace A288155.P1152930294245977574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A036860 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100051 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288155.P1152930294245977574

/-! ## A288155.P7802135369161103040

`eq[A007318(A036860(n+1)), A220129(n)]`
-/

namespace A288155.P7802135369161103040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A036860 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220129 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288155.P7802135369161103040

/-! ## A288155.P15363116204303758515

`A219696(n+1)+A008836(A001045(n+4))`
-/

namespace A288155.P15363116204303758515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219696 (n + 1) + A008836 (A001045 (n + 4)).toNat

end

end A288155.P15363116204303758515

/-!
# A288156: Two even followed by three odd integers: the pattern is (0+2k, 0+2k, 1+2k, 1+2k, 1+2k) for k >= 0.

The programs for A288156, the canonical program `A288156.P14430110331718974449` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288156 has offset 0).

The definition of A288156 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288156.P14430110331718974449

`floor((2*n+1)/5)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288156

/-- `floor((2*n+1)/5)` -/
def P14430110331718974449.Spec : Prop :=
  ∀ n, P14430110331718974449.a n = A288156 n

theorem P14430110331718974449.correct : P14430110331718974449.Spec := by
  intro n
  simp only [A288156]

end A288156

/-! ## A288156.P11141631412024316552

`ogf((x^2+x^5)/(1-x-x^5+x^6))`
-/

namespace A288156.P11141631412024316552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 0, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A288156.P11141631412024316552

namespace A288156

/-- `ogf((x^2+x^5)/(1-x-x^5+x^6))` -/
def P11141631412024316552.Spec : Prop :=
  ∀ n, P11141631412024316552.a n = A288156 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P11141631412024316552.correct : P11141631412024316552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288156, Nat.add_sub_cancel, A288156.P11141631412024316552.a, A288156.P14430110331718974449.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 5 * k ∨ m = 5 * k + 1 ∨ m = 5 * k + 2 ∨ m = 5 * k + 3 ∨ m = 5 * k + 4 := ⟨m / 5, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A288156

/-! ## A288156.P16384337131385483733

`a(n-1)+a(n-5)-a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=1, a(5)=2`
-/

namespace A288156.P16384337131385483733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 1, 1, 2] fun n a =>
  a (n - 1) + a (n - 5) - a (n - 6)

end

end A288156.P16384337131385483733

namespace A288156

/-- `a(n-1)+a(n-5)-a(n-6)` -/
def P16384337131385483733.Spec : Prop :=
  ∀ n, P16384337131385483733.a n = A288156 n

end A288156

/-! ## A288156.P9856889183797000531

`2*a(n-5)-a(n-10)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=1, a(5)=2, a(6)=2, a(7)=3, a(8)=3, a(9)=3`
-/

namespace A288156.P9856889183797000531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 1, 1, 2, 2, 3, 3, 3] fun n a =>
  2 * a (n - 5) - a (n - 10)

end

end A288156.P9856889183797000531

namespace A288156

/-- `2*a(n-5)-a(n-10)` -/
def P9856889183797000531.Spec : Prop :=
  ∀ n, P9856889183797000531.a n = A288156 n

end A288156

/-! ## A288156.P3888104005061702772

`floor(record[xor(1, n)]/5)`
-/

namespace A288156.P3888104005061702772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 5⌋

end

end A288156.P3888104005061702772

namespace A288156

/-- `floor(record[xor(1, n)]/5)` -/
def P3888104005061702772.Spec : Prop :=
  ∀ n, P3888104005061702772.a n = A288156 n

end A288156

/-! ## A288156.P7006117346171599777

`round(record[lcm(2, n)/10])`
-/

namespace A288156.P7006117346171599777
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A288156.P7006117346171599777

namespace A288156

/-- `round(record[lcm(2, n)/10])` -/
def P7006117346171599777.Spec : Prop :=
  ∀ n, P7006117346171599777.a n = A288156 n

end A288156

/-! ## A288156.P10444939561551622700

`fp[∑[n%2+2]]`
-/

namespace A288156.P10444939561551622700
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A288156.P10444939561551622700

namespace A288156

/-- `fp[∑[n%2+2]]` -/
def P10444939561551622700.Spec : Prop :=
  ∀ n, (P10444939561551622700.a n : ℤ) = A288156 n

end A288156

/-! ## A288156.P10337067617906320990

`fp[∑[and(1, n)+2]]`
-/

namespace A288156.P10337067617906320990
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A288156.P10337067617906320990

namespace A288156

/-- `fp[∑[and(1, n)+2]]` -/
def P10337067617906320990.Spec : Prop :=
  ∀ n, (P10337067617906320990.a n : ℤ) = A288156 n

end A288156

/-! ## A288156.P9081817218230385501

`∑[char[∑[4-gcd(2, n)]]]`
-/

namespace A288156.P9081817218230385501
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (Nat.gcd 2 n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288156.P9081817218230385501

namespace A288156

/-- `∑[char[∑[4-gcd(2, n)]]]` -/
def P9081817218230385501.Spec : Prop :=
  ∀ n, (P9081817218230385501.a n : ℤ) = A288156 n

end A288156

/-! ## A288156.P8311962488036171527

`∑[char[∑[and(1, n)+2]]]`
-/

namespace A288156.P8311962488036171527
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288156.P8311962488036171527

namespace A288156

/-- `∑[char[∑[and(1, n)+2]]]` -/
def P8311962488036171527.Spec : Prop :=
  ∀ n, (P8311962488036171527.a n : ℤ) = A288156 n

end A288156

/-! ## A288156.P17479430261552203079

`fp[∑[and(3, n²-2)]]`
-/

namespace A288156.P17479430261552203079
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 ((n ^ 2 : ℤ) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A288156.P17479430261552203079

namespace A288156

/-- `fp[∑[and(3, n²-2)]]` -/
def P17479430261552203079.Spec : Prop :=
  ∀ n, (P17479430261552203079.a n : ℤ) = A288156 n

end A288156

/-! ## A288156.P10923373453611595509

`fp[∑[3-char[2*n]]]`
-/

namespace A288156.P10923373453611595509
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A288156.P10923373453611595509

namespace A288156

/-- `fp[∑[3-char[2*n]]]` -/
def P10923373453611595509.Spec : Prop :=
  ∀ n, (P10923373453611595509.a n : ℤ) = A288156 n

end A288156

/-! ## A288156.P11486642881928713510

`round((2*n-cos(1))/5)`
-/

namespace A288156.P11486642881928713510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((2 * n : ℝ) - Real.cos (1 : ℝ)) / 5)

end

end A288156.P11486642881928713510

namespace A288156

/-- `round((2*n-cos(1))/5)` -/
def P11486642881928713510.Spec : Prop :=
  ∀ n, P11486642881928713510.a n = A288156 n

end A288156

/-! ## A288156.P2586355572128308013

`round((2*n-sin(1))/5)`
-/

namespace A288156.P2586355572128308013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((2 * n : ℝ) - Real.sin (1 : ℝ)) / 5)

end

end A288156.P2586355572128308013

namespace A288156

/-- `round((2*n-sin(1))/5)` -/
def P2586355572128308013.Spec : Prop :=
  ∀ n, P2586355572128308013.a n = A288156 n

end A288156

/-! ## A288156.P2449058881368590743

`round((cos(3)+2*n)/5)`
-/

namespace A288156.P2449058881368590743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.cos (3 : ℝ) + (2 * n : ℝ)) / 5)

end

end A288156.P2449058881368590743

namespace A288156

/-- `round((cos(3)+2*n)/5)` -/
def P2449058881368590743.Spec : Prop :=
  ∀ n, P2449058881368590743.a n = A288156 n

end A288156

/-! ## A288156.P17640547246034580120

`ceil(cos(4)+2*n/5)`
-/

namespace A288156.P17640547246034580120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (4 : ℝ) + ((2 * n : ℚ) / 5 : ℝ)⌉

end

end A288156.P17640547246034580120

namespace A288156

/-- `ceil(cos(4)+2*n/5)` -/
def P17640547246034580120.Spec : Prop :=
  ∀ n, P17640547246034580120.a n = A288156 n

end A288156

/-! ## A288156.P6656216468848726075

`ceil(sin(4)+2*n/5)`
-/

namespace A288156.P6656216468848726075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (4 : ℝ) + ((2 * n : ℚ) / 5 : ℝ)⌉

end

end A288156.P6656216468848726075

namespace A288156

/-- `ceil(sin(4)+2*n/5)` -/
def P6656216468848726075.Spec : Prop :=
  ∀ n, P6656216468848726075.a n = A288156 n

end A288156

/-! ## A288156.P417805571699445985

`round(tan(3)+2*n/5)`
-/

namespace A288156.P417805571699445985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tan (3 : ℝ) + ((2 * n : ℚ) / 5 : ℝ))

end

end A288156.P417805571699445985

namespace A288156

/-- `round(tan(3)+2*n/5)` -/
def P417805571699445985.Spec : Prop :=
  ∀ n, P417805571699445985.a n = A288156 n

end A288156

/-! ## A288156.P17795329607592740559

`round((sin(4)+2*n)/5)`
-/

namespace A288156.P17795329607592740559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.sin (4 : ℝ) + (2 * n : ℝ)) / 5)

end

end A288156.P17795329607592740559

namespace A288156

/-- `round((sin(4)+2*n)/5)` -/
def P17795329607592740559.Spec : Prop :=
  ∀ n, P17795329607592740559.a n = A288156 n

end A288156

/-! ## A288156.P9277045503268443760

`ceil(2*n/5-atan(1))`
-/

namespace A288156.P9277045503268443760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * n : ℚ) / 5 : ℝ) - Real.arctan (1 : ℝ)⌉

end

end A288156.P9277045503268443760

namespace A288156

/-- `ceil(2*n/5-atan(1))` -/
def P9277045503268443760.Spec : Prop :=
  ∀ n, P9277045503268443760.a n = A288156 n

end A288156

/-!
# A288157: Number of bases b < n where the digits of n are not all different.

The programs for A288157, there is no canonical definition to state claims against.
-/

/-! ## A288157.P6319952579203117380

`n-A270832(n+1)`
-/

namespace A288157.P6319952579203117380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A270832 (n + 1)

end

end A288157.P6319952579203117380

/-! ## A288157.P17548838318488674318

`abs(A270832(1+n)+A001489(n))`
-/

namespace A288157.P17548838318488674318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A270832 (1 + n) + A001489 n|

end

end A288157.P17548838318488674318

/-! ## A288157.P7678393166277523441

`A061601(A270832(1+n)+A061601(n))`
-/

namespace A288157.P7678393166277523441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 (A270832 (1 + n) + A061601 n).toNat

end

end A288157.P7678393166277523441

/-! ## A288157.P6635706261735575368

`A000196((A270832(n+1)+A001489(n))²)`
-/

namespace A288157.P6635706261735575368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((A270832 (n + 1) + A001489 n) ^ 2).toNat

end

end A288157.P6635706261735575368

/-! ## A288157.P16226429687770452934

`A171960(A270832(n+1)+A171960(n))`
-/

namespace A288157.P16226429687770452934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171960 (A270832 (n + 1) + A171960 n).toNat

end

end A288157.P16226429687770452934

/-! ## A288157.P11263661444077951325

`A025581(A270832(n+1)+∑[n])`
-/

namespace A288157.P11263661444077951325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A270832 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A288157.P11263661444077951325

/-!
# A288159: a(n) = smallest k such that k*n*2^n+1 is prime.

The programs for A288159, there is no canonical definition to state claims against.
-/

/-! ## A288159.P2975509988998843466

`A023416(A243581(n+1))-A334566(n+1)`
-/

namespace A288159.P2975509988998843466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A243581 (n + 1)).toNat - A334566 (n + 1)

end

end A288159.P2975509988998843466

/-! ## A288159.P9917213134779443928

`A193524(A331250(n+1))+A103893(n+4)`
-/

namespace A288159.P9917213134779443928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193524 (A331250 (n + 1)).toNat + A103893 (n + 4)

end

end A288159.P9917213134779443928

/-!
# A288161: Denominator of half moments of Rvachëv function.

The programs for A288161, there is no canonical definition to state claims against.
-/

/-! ## A288161.P14741980389461407345

`A225316(A364317(n+2))`
-/

namespace A288161.P14741980389461407345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225316 (A364317 (n + 2)).toNat

end

end A288161.P14741980389461407345

/-!
# A288162: Numbers whose prime factors are 2 and 13.

The programs for A288162, there is no canonical definition to state claims against.
-/

/-! ## A288162.P17301218203250023302

`26*A107326(n+1)`
-/

namespace A288162.P17301218203250023302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  26 * A107326 (n + 1)

end

end A288162.P17301218203250023302

/-! ## A288162.P4972977017720484877

`26*∪[2*A107462(n+1), A107462(n+1)]`
-/

namespace A288162.P4972977017720484877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A107462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A288162.P4972977017720484877

/-! ## A288162.P14601874252318399991

`A252994(A107326(n+1))`
-/

namespace A288162.P14601874252318399991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252994 (A107326 (n + 1)).toNat

end

end A288162.P14601874252318399991

/-! ## A288162.P9489804262422707536

`∩[A107326(n+1), A114989(n+1)]`
-/

namespace A288162.P9489804262422707536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288162.P9489804262422707536

/-! ## A288162.P18297701479245928022

`∩[A389197(n+1), A252994(n)]`
-/

namespace A288162.P18297701479245928022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389197 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288162.P18297701479245928022

/-!
# A288163: Integers related to the half moments of Rvachëv function.

The programs for A288163, there is no canonical definition to state claims against.
-/

/-! ## A288163.P1924741307905385849

`A059708(A127696(n)+1)`
-/

namespace A288163.P1924741307905385849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059708 (A127696 n + 1).toNat

end

end A288163.P1924741307905385849

/-!
# A288165: Expansion of x^4/((1-x^4)*(1-x^3)*(1-x^6)*(1-x^9)).

The programs for A288165, the canonical program `A288165.P9618808903215978726` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288165 has offset 0).

The definition of A288165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x^4/(1-x^3-x^4-x^6+x^7+x^10+x^12+x^15-x^16-x^18-x^19+x^22))` (program `A288165.P9618808903215978726`, by `A288165.P9618808903215978726.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288165.P9618808903215978726

`ogf(x^4/(1-x^3-x^4-x^6+x^7+x^10+x^12+x^15-x^16-x^18-x^19+x^22))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288165

/-- `ogf(x^4/(1-x^3-x^4-x^6+x^7+x^10+x^12+x^15-x^16-x^18-x^19+x^22))` -/
def P9618808903215978726.Spec : Prop :=
  ∀ n, P9618808903215978726.a n = A288165 n

theorem P9618808903215978726.correct : P9618808903215978726.Spec := by
  intro n
  simp only [A288165]

end A288165

/-! ## A288165.P10421968656906634686

`A008681(n)-A029274(n)`
-/

namespace A288165.P10421968656906634686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008681 n - A029274 n

end

end A288165.P10421968656906634686

namespace A288165

/-- `A008681(n)-A029274(n)` -/
def P10421968656906634686.Spec : Prop :=
  ∀ n, P10421968656906634686.a n = A288165 n

end A288165

/-! ## A288165.P5831388046944301528

`A029139(n)-A029152(n)`
-/

namespace A288165.P5831388046944301528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A029152 n

end

end A288165.P5831388046944301528

namespace A288165

/-- `A029139(n)-A029152(n)` -/
def P5831388046944301528.Spec : Prop :=
  ∀ n, P5831388046944301528.a n = A288165 n

end A288165

/-! ## A288165.P13007968969849985337

`A029139(n)-A008763(A008611(n)+3)`
-/

namespace A288165.P13007968969849985337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A008763 (A008611 n + 3).toNat

end

end A288165.P13007968969849985337

namespace A288165

/-- `A029139(n)-A008763(A008611(n)+3)` -/
def P13007968969849985337.Spec : Prop :=
  ∀ n, P13007968969849985337.a n = A288165 n

end A288165

/-! ## A288165.P16035932654798670719

`A029139(n)-A008763(A291357(2*n+1)+A002264(n))`
-/

namespace A288165.P16035932654798670719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A008763 (A291357 (2 * n + 1) + A002264 n).toNat

end

end A288165.P16035932654798670719

namespace A288165

/-- `A029139(n)-A008763(A291357(2*n+1)+A002264(n))` -/
def P16035932654798670719.Spec : Prop :=
  ∀ n, P16035932654798670719.a n = A288165 n

end A288165

/-! ## A288165.P8227228932169006329

`A029425(Δ[n²])`
-/

namespace A288165.P8227228932169006329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029425 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288165.P8227228932169006329

namespace A288165

/-- `A029425(Δ[n²])` -/
def P8227228932169006329.Spec : Prop :=
  ∀ n, P8227228932169006329.a n = A288165 n

end A288165

/-! ## A288165.P16296178943907000423

`A029139(n)-A029356(2*n)`
-/

namespace A288165.P16296178943907000423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A029356 (2 * n)

end

end A288165.P16296178943907000423

namespace A288165

/-- `A029139(n)-A029356(2*n)` -/
def P16296178943907000423.Spec : Prop :=
  ∀ n, P16296178943907000423.a n = A288165 n

end A288165

/-! ## A288165.P17854760046507714635

`abs(A029356(A005843(n))-A029139(n))`
-/

namespace A288165.P17854760046507714635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A029356 (A005843 n).toNat - A029139 n|

end

end A288165.P17854760046507714635

namespace A288165

/-- `abs(A029356(A005843(n))-A029139(n))` -/
def P17854760046507714635.Spec : Prop :=
  ∀ n, P17854760046507714635.a n = A288165 n

end A288165

/-! ## A288165.P17416257292516646103

`A029238(A165754(2*n))+A025814(n)-A029152(n)`
-/

namespace A288165.P17416257292516646103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029238 (A165754 (2 * n)).toNat + A025814 n - A029152 n

end

end A288165.P17416257292516646103

namespace A288165

/-- `A029238(A165754(2*n))+A025814(n)-A029152(n)` -/
def P17416257292516646103.Spec : Prop :=
  ∀ n, P17416257292516646103.a n = A288165 n

end A288165

/-! ## A288165.P9877936896846194477

`A029139(n)-A340760(2*(A008611(n)+1))`
-/

namespace A288165.P9877936896846194477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A340760 (2 * (A008611 n + 1)).toNat

end

end A288165.P9877936896846194477

namespace A288165

/-- `A029139(n)-A340760(2*(A008611(n)+1))` -/
def P9877936896846194477.Spec : Prop :=
  ∀ n, P9877936896846194477.a n = A288165 n

end A288165

/-! ## A288165.P2855105213757056478

`A029139(n)-A340760(A008611(n)+A008611(n)+2)`
-/

namespace A288165.P2855105213757056478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A340760 (A008611 n + (A008611 n + 2)).toNat

end

end A288165.P2855105213757056478

namespace A288165

/-- `A029139(n)-A340760(A008611(n)+A008611(n)+2)` -/
def P2855105213757056478.Spec : Prop :=
  ∀ n, P2855105213757056478.a n = A288165 n

end A288165

/-! ## A288165.P16156720344970702110

`A029139(n)-A340760(A133310(n)+3)`
-/

namespace A288165.P16156720344970702110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 n - A340760 (A133310 n + 3).toNat

end

end A288165.P16156720344970702110

namespace A288165

/-- `A029139(n)-A340760(A133310(n)+3)` -/
def P16156720344970702110.Spec : Prop :=
  ∀ n, P16156720344970702110.a n = A288165 n

end A288165

/-!
# A288166: Expansion of x^5/((1-x^5)*(1-x^4)*(1-x^8)*(1-x^12)*(1-x^16)).

The programs for A288166, there is no canonical definition to state claims against.
-/

/-! ## A288166.P9935966675360336453

`A005136(3*A035676(2*n+3))`
-/

namespace A288166.P9935966675360336453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (3 * A035676 (2 * n + 3)).toNat

end

end A288166.P9935966675360336453

/-! ## A288166.P15701659787142579676

`A087897(A273278(n)%A325700(3*(n+1)))`
-/

namespace A288166.P15701659787142579676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 (Int.tmod (A273278 n) (A325700 (3 * (n + 1)))).toNat

end

end A288166.P15701659787142579676

/-! ## A288166.P14848409698188632989

`A005089(A007662(n)%A256081(3*n+4))`
-/

namespace A288166.P14848409698188632989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005089 (Int.tmod (A007662 n) (A256081 (3 * n + 4))).toNat

end

end A288166.P14848409698188632989

/-!
# A288167: Fixed point of the mapping 00->0010, 1->000, starting with 00.

The programs for A288167, the canonical program `A288167.P5459900219054978241` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288167 has offset 1).

The definition of A288167 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288167.P5459900219054978241

`Δ[fp[A288169(n+1)]]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288167

/-- `Δ[fp[A288169(n+1)]]` -/
def P5459900219054978241.Spec : Prop :=
  ∀ n, P5459900219054978241.a n = A288167 (n + 1)

theorem P5459900219054978241.correct : P5459900219054978241.Spec := by
  intro n
  simp only [A288167, Nat.add_sub_cancel]

end A288167

/-! ## A288167.P4870637909635974854

`char[A288169(1+n)-1]`
-/

namespace A288167.P4870637909635974854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288169 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288167.P4870637909635974854

namespace A288167

/-- `char[A288169(1+n)-1]` -/
def P4870637909635974854.Spec : Prop :=
  ∀ n, (P4870637909635974854.a n : ℤ) = A288167 (n + 1)

end A288167

/-! ## A288167.P9812156794058616902

`1-char[A288168(1+n)-1]`
-/

namespace A288167.P9812156794058616902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288168 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288167.P9812156794058616902

namespace A288167

/-- `1-char[A288168(1+n)-1]` -/
def P9812156794058616902.Spec : Prop :=
  ∀ n, P9812156794058616902.a n = A288167 (n + 1)

end A288167

/-! ## A288167.P17763972540438158502

`char[A249034(n+1)-A085423(n+2)-1]`
-/

namespace A288167.P17763972540438158502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249034 (n + 1) - A085423 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288167.P17763972540438158502

namespace A288167

/-- `char[A249034(n+1)-A085423(n+2)-1]` -/
def P17763972540438158502.Spec : Prop :=
  ∀ n, (P17763972540438158502.a n : ℤ) = A288167 (n + 1)

end A288167

/-! ## A288167.P14581884720561619965

`char[A023443(comp[A288168(n+1)])]`
-/

namespace A288167.P14581884720561619965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288168 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288167.P14581884720561619965

namespace A288167

/-- `char[A023443(comp[A288168(n+1)])]` -/
def P14581884720561619965.Spec : Prop :=
  ∀ n, (P14581884720561619965.a n : ℤ) = A288167 (n + 1)

end A288167

/-! ## A288167.P17741411934897128956

`char[A023443(A249034(n+1)-A085423(n+2))]`
-/

namespace A288167.P17741411934897128956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A249034 (n + 1) - A085423 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288167.P17741411934897128956

namespace A288167

/-- `char[A023443(A249034(n+1)-A085423(n+2))]` -/
def P17741411934897128956.Spec : Prop :=
  ∀ n, (P17741411934897128956.a n : ℤ) = A288167 (n + 1)

end A288167

/-!
# A288168: Positions of 0 in A288167; complement of A288169.

The programs for A288168, the canonical program `A288168.P8686047585934203715` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288168 has offset 1).

The definition of A288168 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288168.P8686047585934203715

`comp[A288169(1+n)-1]+1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288168

/-- `comp[A288169(1+n)-1]+1` -/
def P8686047585934203715.Spec : Prop :=
  ∀ n, (P8686047585934203715.a n : ℤ) = A288168 (n + 1)

theorem P8686047585934203715.correct : P8686047585934203715.Spec := by
  intro n
  simp only [A288168, Nat.add_sub_cancel]

end A288168

/-! ## A288168.P15399863803019403217

`eq[0, A288167(1+n)]+1`
-/

namespace A288168.P15399863803019403217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288167 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288168.P15399863803019403217

namespace A288168

/-- `eq[0, A288167(1+n)]+1` -/
def P15399863803019403217.Spec : Prop :=
  ∀ n, (P15399863803019403217.a n : ℤ) = A288168 (n + 1)

end A288168

/-! ## A288168.P8296709394930612923

`a(n-1)+A288167(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A288168.P8296709394930612923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A288167 (a (n - 1) + 1).toNat + 1)

end

end A288168.P8296709394930612923

namespace A288168

/-- `a(n-1)+A288167(a(n-1)+1)+1` -/
def P8296709394930612923.Spec : Prop :=
  ∀ n, P8296709394930612923.a n = A288168 (n + 1)

end A288168

/-! ## A288168.P13954871296553181360

`record[n+1-A288167(n+1)*A288169(n+1)]`
-/

namespace A288168.P13954871296553181360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288167 (n + 1) * A288169 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288168.P13954871296553181360

namespace A288168

/-- `record[n+1-A288167(n+1)*A288169(n+1)]` -/
def P13954871296553181360.Spec : Prop :=
  ∀ n, P13954871296553181360.a n = A288168 (n + 1)

end A288168

/-! ## A288168.P15922316198744949707

`record[A288167(A032742(n+1))+A032742(n+1)]`
-/

namespace A288168.P15922316198744949707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288167 (A032742 (n + 1)).toNat + A032742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288168.P15922316198744949707

namespace A288168

/-- `record[A288167(A032742(n+1))+A032742(n+1)]` -/
def P15922316198744949707.Spec : Prop :=
  ∀ n, P15922316198744949707.a n = A288168 (n + 1)

end A288168

/-! ## A288168.P9970690785094422340

`record[n+1-A288167(n+1)*A288170(n)]`
-/

namespace A288168.P9970690785094422340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288167 (n + 1) * A288170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288168.P9970690785094422340

namespace A288168

/-- `record[n+1-A288167(n+1)*A288170(n)]` -/
def P9970690785094422340.Spec : Prop :=
  ∀ n, P9970690785094422340.a n = A288168 (n + 1)

end A288168

/-!
# A288169: Positions of 1 in A288167; complement of A288168.

The programs for A288169, the canonical program `A288169.P9463209400602246047` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288169 has offset 1).

The definition of A288169 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288169.P9463209400602246047

`A249034(n+1)-A085423(n+2)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288169

/-- `A249034(n+1)-A085423(n+2)` -/
def P9463209400602246047.Spec : Prop :=
  ∀ n, P9463209400602246047.a n = A288169 (n + 1)

theorem P9463209400602246047.correct : P9463209400602246047.Spec := by
  intro n
  simp only [A288169, Nat.add_sub_cancel]

end A288169

/-! ## A288169.P2930859496038583695

`A131323(n+1)-A059939(A293990(n))`
-/

namespace A288169.P2930859496038583695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131323 (n + 1) - A059939 (A293990 n).toNat

end

end A288169.P2930859496038583695

namespace A288169

/-- `A131323(n+1)-A059939(A293990(n))` -/
def P2930859496038583695.Spec : Prop :=
  ∀ n, P2930859496038583695.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P3592372532823468429

`eq[1, A288167(n+1)]+1`
-/

namespace A288169.P3592372532823468429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288167 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288169.P3592372532823468429

namespace A288169

/-- `eq[1, A288167(n+1)]+1` -/
def P3592372532823468429.Spec : Prop :=
  ∀ n, (P3592372532823468429.a n : ℤ) = A288169 (n + 1)

end A288169

/-! ## A288169.P734765585404937139

`filter[A090964(n), A288167(#)]`
-/

namespace A288169.P734765585404937139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P734765585404937139

namespace A288169

/-- `filter[A090964(n), A288167(#)]` -/
def P734765585404937139.Spec : Prop :=
  ∀ n, P734765585404937139.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P4800146746016499663

`filter[A092486(n), A288167(#)]`
-/

namespace A288169.P4800146746016499663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P4800146746016499663

namespace A288169

/-- `filter[A092486(n), A288167(#)]` -/
def P4800146746016499663.Spec : Prop :=
  ∀ n, P4800146746016499663.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P11053118219435279697

`filter[A116966(n), A288167(#)]`
-/

namespace A288169.P11053118219435279697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P11053118219435279697

namespace A288169

/-- `filter[A116966(n), A288167(#)]` -/
def P11053118219435279697.Spec : Prop :=
  ∀ n, P11053118219435279697.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P12131109513955628369

`filter[A133259(n), A288167(#)]`
-/

namespace A288169.P12131109513955628369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P12131109513955628369

namespace A288169

/-- `filter[A133259(n), A288167(#)]` -/
def P12131109513955628369.Spec : Prop :=
  ∀ n, P12131109513955628369.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P7947900571738361161

`filter[A140595(n), A288167(#)]`
-/

namespace A288169.P7947900571738361161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P7947900571738361161

namespace A288169

/-- `filter[A140595(n), A288167(#)]` -/
def P7947900571738361161.Spec : Prop :=
  ∀ n, P7947900571738361161.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P14049955499691152026

`filter[A263449(n), A288167(#)]`
-/

namespace A288169.P14049955499691152026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P14049955499691152026

namespace A288169

/-- `filter[A263449(n), A288167(#)]` -/
def P14049955499691152026.Spec : Prop :=
  ∀ n, P14049955499691152026.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P17864339564116052987

`filter[A263694(n), A288167(#)]`
-/

namespace A288169.P17864339564116052987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263694 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P17864339564116052987

namespace A288169

/-- `filter[A263694(n), A288167(#)]` -/
def P17864339564116052987.Spec : Prop :=
  ∀ n, P17864339564116052987.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P6007438863310087728

`filter[A271830(n), A288167(#)]`
-/

namespace A288169.P6007438863310087728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P6007438863310087728

namespace A288169

/-- `filter[A271830(n), A288167(#)]` -/
def P6007438863310087728.Spec : Prop :=
  ∀ n, P6007438863310087728.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P11515171502749143449

`filter[A271833(n), A288167(#)]`
-/

namespace A288169.P11515171502749143449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271833 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P11515171502749143449

namespace A288169

/-- `filter[A271833(n), A288167(#)]` -/
def P11515171502749143449.Spec : Prop :=
  ∀ n, P11515171502749143449.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P891356553128116920

`filter[A344180(n), A288167(#)]`
-/

namespace A288169.P891356553128116920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P891356553128116920

namespace A288169

/-- `filter[A344180(n), A288167(#)]` -/
def P891356553128116920.Spec : Prop :=
  ∀ n, P891356553128116920.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P7530115459943963643

`filter[A014681(n+1), A288167(#)]`
-/

namespace A288169.P7530115459943963643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P7530115459943963643

namespace A288169

/-- `filter[A014681(n+1), A288167(#)]` -/
def P7530115459943963643.Spec : Prop :=
  ∀ n, P7530115459943963643.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P7687910080059851378

`filter[A054027(n+1), A288167(#)]`
-/

namespace A288169.P7687910080059851378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P7687910080059851378

namespace A288169

/-- `filter[A054027(n+1), A288167(#)]` -/
def P7687910080059851378.Spec : Prop :=
  ∀ n, P7687910080059851378.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P5421065183655098535

`filter[A055266(n+1), A288167(#)]`
-/

namespace A288169.P5421065183655098535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P5421065183655098535

namespace A288169

/-- `filter[A055266(n+1), A288167(#)]` -/
def P5421065183655098535.Spec : Prop :=
  ∀ n, P5421065183655098535.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P3834981593410799856

`filter[A056699(n+1), A288167(#)]`
-/

namespace A288169.P3834981593410799856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P3834981593410799856

namespace A288169

/-- `filter[A056699(n+1), A288167(#)]` -/
def P3834981593410799856.Spec : Prop :=
  ∀ n, P3834981593410799856.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P3732943841815874921

`filter[A063992(n+1), A288167(#)]`
-/

namespace A288169.P3732943841815874921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P3732943841815874921

namespace A288169

/-- `filter[A063992(n+1), A288167(#)]` -/
def P3732943841815874921.Spec : Prop :=
  ∀ n, P3732943841815874921.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P15168368464041482708

`filter[A305980(n+1), A288167(#)]`
-/

namespace A288169.P15168368464041482708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P15168368464041482708

namespace A288169

/-- `filter[A305980(n+1), A288167(#)]` -/
def P15168368464041482708.Spec : Prop :=
  ∀ n, P15168368464041482708.a n = A288169 (n + 1)

end A288169

/-! ## A288169.P17713784456312189470

`filter[A319702(n+1), A288167(#)]`
-/

namespace A288169.P17713784456312189470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288167 (f1 j).toNat = 1) n)

end

end A288169.P17713784456312189470

namespace A288169

/-- `filter[A319702(n+1), A288167(#)]` -/
def P17713784456312189470.Spec : Prop :=
  ∀ n, P17713784456312189470.a n = A288169 (n + 1)

end A288169

/-!
# A288170: a(n) = 3*a(n-1) - a(n-2) - 4*a(n-3) + 2*a(n-4) for n >= 4, where a(0) = 2, a(1) = 4, a(2) = 8, a(3) = 16, a(4) = 34, a(5) = 70 .

The programs for A288170, the canonical program `A288170.P5106723988119840084` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288170 has offset 0).

The definition of A288170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288170.P5106723988119840084

`ogf((2-2x-2x^2+2x^3+2x^4)/(1-3x+x^2+3x^3-2x^4))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288170

/-- `ogf((2-2x-2x^2+2x^3+2x^4)/(1-3x+x^2+3x^3-2x^4))` -/
def P5106723988119840084.Spec : Prop :=
  ∀ n, P5106723988119840084.a n = A288170 n

theorem P5106723988119840084.correct : P5106723988119840084.Spec := by
  intro n
  simp only [A288170]

end A288170

/-! ## A288170.P4851559337114020066

`(n+1)%2+2*a(n-1)-3+n` with `a(0)=2, a(1)=4`
-/

namespace A288170.P4851559337114020066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  (((n + 1) % 2 : ℕ) : ℤ) + 2 * a (n - 1) - 3 + (n : ℤ)

end

end A288170.P4851559337114020066

namespace A288170

/-- `(n+1)%2+2*a(n-1)-3+n` -/
def P4851559337114020066.Spec : Prop :=
  ∀ n, P4851559337114020066.a n = A288170 n

/-- Found by the tactic `generating_function`. -/
theorem P4851559337114020066.correct : P4851559337114020066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288170, Nat.add_sub_cancel, A288170.P4851559337114020066.a, A288170.P5106723988119840084.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288170

/-! ## A288170.P10927179263334360891

`and(1, n+1)+2*a(n-1)-3+n` with `a(0)=2, a(1)=4`
-/

namespace A288170.P10927179263334360891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  (Nat.land 1 (n + 1) : ℤ) + 2 * a (n - 1) - 3 + (n : ℤ)

end

end A288170.P10927179263334360891

namespace A288170

/-- `and(1, n+1)+2*a(n-1)-3+n` -/
def P10927179263334360891.Spec : Prop :=
  ∀ n, P10927179263334360891.a n = A288170 n

end A288170

/-! ## A288170.P9610532487412116609

`A267458(n)-1+2*a(n-1)` with `a(0)=2`
-/

namespace A288170.P9610532487412116609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A267458 n - 1 + 2 * a (n - 1)

end

end A288170.P9610532487412116609

namespace A288170

/-- `A267458(n)-1+2*a(n-1)` -/
def P9610532487412116609.Spec : Prop :=
  ∀ n, P9610532487412116609.a n = A288170 n

end A288170

/-! ## A288170.P15983832747576276328

`2*a(n-1)-A158478(n)+n` with `a(0)=2`
-/

namespace A288170.P15983832747576276328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * a (n - 1) - A158478 n + (n : ℤ)

end

end A288170.P15983832747576276328

namespace A288170

/-- `2*a(n-1)-A158478(n)+n` -/
def P15983832747576276328.Spec : Prop :=
  ∀ n, P15983832747576276328.a n = A288170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15983832747576276328.correct : P15983832747576276328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288170] [A288170.P15983832747576276328.a, A288170.P5106723988119840084.a] [A158478, A158478.P14224120277923389740.a]

end A288170

/-! ## A288170.P12093761743812345643

`A122958(n)+A026635(n)`
-/

namespace A288170.P12093761743812345643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122958 n + A026635 n

end

end A288170.P12093761743812345643

namespace A288170

/-- `A122958(n)+A026635(n)` -/
def P12093761743812345643.Spec : Prop :=
  ∀ n, P12093761743812345643.a n = A288170 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12093761743812345643.correct : P12093761743812345643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288170, Nat.add_sub_cancel, A288170.P12093761743812345643.a, A288170.P5106723988119840084.a, A026635, A026635.P17201144831836056725.a, A122958, A122958.P17438442665224267042.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, -2, 2, 2] [1, -3, 1, 3, -2] [1] [1, -3, 1, 3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A288170

/-! ## A288170.P6345574293010660280

`A257198(n+1)+A133140(n)`
-/

namespace A288170.P6345574293010660280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257198 (n + 1) + A133140 n

end

end A288170.P6345574293010660280

namespace A288170

/-- `A257198(n+1)+A133140(n)` -/
def P6345574293010660280.Spec : Prop :=
  ∀ n, P6345574293010660280.a n = A288170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6345574293010660280.correct : P6345574293010660280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288170] [A288170.P6345574293010660280.a, A288170.P5106723988119840084.a] [A133140, A133140.P6737886990711371856.a, A257198, A257198.P370772002246394196.a]

end A288170

/-! ## A288170.P15356148473975464023

`A052997(n)+A094373(n)-n`
-/

namespace A288170.P15356148473975464023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052997 n + (A094373 n - (n : ℤ))

end

end A288170.P15356148473975464023

namespace A288170

/-- `A052997(n)+A094373(n)-n` -/
def P15356148473975464023.Spec : Prop :=
  ∀ n, P15356148473975464023.a n = A288170 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15356148473975464023.correct : P15356148473975464023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288170, Nat.add_sub_cancel, A288170.P15356148473975464023.a, A288170.P5106723988119840084.a, A052997, A052997.P7242323432822003008.a, A094373, A094373.P16878444854315470639.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, -2, 2, 2] [1, -3, 1, 3, -2] [1] [1, -3, 1, 3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, -1] [1, -3, 2] [1, 0, -1] [1, -3, 1, 3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 0, -1] [1, -2, -1, 2] [1, -1] [1, -3, 1, 3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A288170

/-! ## A288170.P16679968923938308238

`A081253(n+1)+n-A004273(n)`
-/

namespace A288170.P16679968923938308238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081253 (n + 1) + ((n : ℤ) - A004273 n)

end

end A288170.P16679968923938308238

namespace A288170

/-- `A081253(n+1)+n-A004273(n)` -/
def P16679968923938308238.Spec : Prop :=
  ∀ n, P16679968923938308238.a n = A288170 n

end A288170

/-! ## A288170.P13460326031731391146

`2*(A140106(A052928(n)+1)+a(n-1))` with `a(0)=2`
-/

namespace A288170.P13460326031731391146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * (A140106 (A052928 n + 1).toNat + a (n - 1))

end

end A288170.P13460326031731391146

namespace A288170

/-- `2*(A140106(A052928(n)+1)+a(n-1))` -/
def P13460326031731391146.Spec : Prop :=
  ∀ n, P13460326031731391146.a n = A288170 n

end A288170

/-! ## A288170.P11181310415587582277

`A138587(2*n+1)+A016116(2*n)-n`
-/

namespace A288170.P11181310415587582277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138587 (2 * n + 1) + (A016116 (2 * n) - (n : ℤ))

end

end A288170.P11181310415587582277

namespace A288170

/-- `A138587(2*n+1)+A016116(2*n)-n` -/
def P11181310415587582277.Spec : Prop :=
  ∀ n, P11181310415587582277.a n = A288170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11181310415587582277.correct : P11181310415587582277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288170] [A288170.P11181310415587582277.a, A288170.P5106723988119840084.a] [A016116, A016116.P661627231399665482.a, A138587, A138587.P3368848007345646980.a]

end A288170

/-! ## A288170.P6686907631473853994

`A081253(n+1)-A004526(A004275(n))`
-/

namespace A288170.P6686907631473853994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081253 (n + 1) - A004526 (A004275 n).toNat

end

end A288170.P6686907631473853994

namespace A288170

/-- `A081253(n+1)-A004526(A004275(n))` -/
def P6686907631473853994.Spec : Prop :=
  ∀ n, P6686907631473853994.a n = A288170 n

end A288170

/-! ## A288170.P3755427510331141915

`A000051(n)+A026646(n)-A026644(n)`
-/

namespace A288170.P3755427510331141915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n + (A026646 n - A026644 n)

end

end A288170.P3755427510331141915

namespace A288170

/-- `A000051(n)+A026646(n)-A026644(n)` -/
def P3755427510331141915.Spec : Prop :=
  ∀ n, P3755427510331141915.a n = A288170 n

end A288170

/-! ## A288170.P1848737266102566578

`A084172(n+1)+A132045(n)-A084172(n)`
-/

namespace A288170.P1848737266102566578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084172 (n + 1) + (A132045 n - A084172 n)

end

end A288170.P1848737266102566578

namespace A288170

/-- `A084172(n+1)+A132045(n)-A084172(n)` -/
def P1848737266102566578.Spec : Prop :=
  ∀ n, P1848737266102566578.a n = A288170 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1848737266102566578.correct : P1848737266102566578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288170, Nat.add_sub_cancel, A288170.P1848737266102566578.a, A288170.P5106723988119840084.a, A084172, A084172.P9800446366735436527.a, A132045, A132045.P7577447969113283511.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, -2, 2, 2] [1, -3, 1, 3, -2] [1] [1, -3, 1, 3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A288170

/-! ## A288170.P13385169104970445150

`∑[A001045(n+1)]+2^n-A004526(A004275(n))`
-/

namespace A288170.P13385169104970445150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 ^ n : ℤ) - A004526 (A004275 n).toNat

end

end A288170.P13385169104970445150

namespace A288170

/-- `∑[A001045(n+1)]+2^n-A004526(A004275(n))` -/
def P13385169104970445150.Spec : Prop :=
  ∀ n, P13385169104970445150.a n = A288170 n

end A288170

/-! ## A288170.P10393598902125172518

`A000975(n+1)+A000079(n)-A004526(A004275(n))`
-/

namespace A288170.P10393598902125172518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 (n + 1) + A000079 n - A004526 (A004275 n).toNat

end

end A288170.P10393598902125172518

namespace A288170

/-- `A000975(n+1)+A000079(n)-A004526(A004275(n))` -/
def P10393598902125172518.Spec : Prop :=
  ∀ n, P10393598902125172518.a n = A288170 n

end A288170

/-! ## A288170.P16792953443469812298

`A131577(n+1)+A000975(n+1)-A004526(A004275(n))`
-/

namespace A288170.P16792953443469812298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (n + 1) + A000975 (n + 1) - A004526 (A004275 n).toNat

end

end A288170.P16792953443469812298

namespace A288170

/-- `A131577(n+1)+A000975(n+1)-A004526(A004275(n))` -/
def P16792953443469812298.Spec : Prop :=
  ∀ n, P16792953443469812298.a n = A288170 n

end A288170

/-! ## A288170.P17250840527894883053

`A000051(n)+A000975(n+1)-1-A004526(A004275(n))`
-/

namespace A288170.P17250840527894883053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n + (A000975 (n + 1) - 1) - A004526 (A004275 n).toNat

end

end A288170.P17250840527894883053

namespace A288170

/-- `A000051(n)+A000975(n+1)-1-A004526(A004275(n))` -/
def P17250840527894883053.Spec : Prop :=
  ∀ n, P17250840527894883053.a n = A288170 n

end A288170

/-! ## A288170.P1820363666457754018

`A026646(n+1)-(A084640(n)+A026644(n))`
-/

namespace A288170.P1820363666457754018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026646 (n + 1) - (A084640 n + A026644 n)

end

end A288170.P1820363666457754018

namespace A288170

/-- `A026646(n+1)-(A084640(n)+A026644(n))` -/
def P1820363666457754018.Spec : Prop :=
  ∀ n, P1820363666457754018.a n = A288170 n

end A288170

/-!
# A288171: Lexicographically earliest sequence of distinct positive terms such that, for any n > 0, a(n)*a(n+3) has at least 5 distinct prime factors.

The programs for A288171, there is no canonical definition to state claims against.
-/

/-! ## A288171.P1019744665654288617

`A335049(A001359(n+1)-A329898(n+1))`
-/

namespace A288171.P1019744665654288617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335049 (A001359 (n + 1) - A329898 (n + 1)).toNat

end

end A288171.P1019744665654288617

/-!
# A288173: Fixed point of the mapping 00->0010, 1->001, starting with 00.

The programs for A288173, there is no canonical definition to state claims against.
-/

/-! ## A288173.P11158417913256728627

`Δ[fp[A288175(n+1)]]`
-/

namespace A288173.P11158417913256728627
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288175 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288173.P11158417913256728627

/-! ## A288173.P1399737502045368042

`char[A288175(1+n)-1]`
-/

namespace A288173.P1399737502045368042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288175 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288173.P1399737502045368042

/-! ## A288173.P13355806437613747251

`char[comp[A288174(n+1)-1]]`
-/

namespace A288173.P13355806437613747251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288174 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288173.P13355806437613747251

/-! ## A288173.P5288614940264210229

`char[abs(A288175(A028310(n))-1)]`
-/

namespace A288173.P5288614940264210229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288175 (A028310 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288173.P5288614940264210229

/-! ## A288173.P3181293380358390508

`char[abs(A288175(A080513(n))-1)]`
-/

namespace A288173.P3181293380358390508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288175 (A080513 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288173.P3181293380358390508

/-! ## A288173.P1843350796261742374

`A156258(Δ[comp[A288175(n+1)+n]]+1)`
-/

namespace A288173.P1843350796261742374
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288175 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156258 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288173.P1843350796261742374

/-! ## A288173.P12444601128258162986

`A289026(Δ[comp[A288175(n+1)+n]])-1`
-/

namespace A288173.P12444601128258162986
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288175 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289026 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A288173.P12444601128258162986

/-! ## A288173.P17121000545076854587

`char[A023443(comp[A288174(n+1)])]`
-/

namespace A288173.P17121000545076854587
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288174 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288173.P17121000545076854587

/-!
# A288174: Positions of 0 in A288173; complement of A288175.

The programs for A288174, there is no canonical definition to state claims against.
-/

/-! ## A288174.P14641882601861754163

`comp[A288175(n+1)-1]+1`
-/

namespace A288174.P14641882601861754163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288175 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288174.P14641882601861754163

/-! ## A288174.P3006578479926336764

`eq[0, A288173(1+n)]+1`
-/

namespace A288174.P3006578479926336764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288174.P3006578479926336764

/-! ## A288174.P2717967247232437560

`lt[A288173(n+1), 1]+1`
-/

namespace A288174.P2717967247232437560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288174.P2717967247232437560

/-! ## A288174.P9280204924189720312

`a(n-1)+A288173(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A288174.P9280204924189720312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A288173 (a (n - 1) + 1).toNat + 1)

end

end A288174.P9280204924189720312

/-! ## A288174.P9151204067980120134

`lt[n*A288173(A028310(n)), n]`
-/

namespace A288174.P9151204067980120134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288173 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288174.P9151204067980120134

/-! ## A288174.P10198348358884292775

`record[n+1-A000005(n+1)*A288173(n+1)]`
-/

namespace A288174.P10198348358884292775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000005 (n + 1) * A288173 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288174.P10198348358884292775

/-! ## A288174.P17201944073269577985

`record[n+1-A288173(n+1)*A288175(n+1)]`
-/

namespace A288174.P17201944073269577985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288173 (n + 1) * A288175 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288174.P17201944073269577985

/-! ## A288174.P4594710797686110715

`record[gcd(n+1, A288173(n+1)*A344970(n+1))]`
-/

namespace A288174.P4594710797686110715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A288173 (n + 1) * A344970 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288174.P4594710797686110715

/-! ## A288174.P11854269900429823359

`lt[A288173(A028310(n)), A057427(n)]`
-/

namespace A288174.P11854269900429823359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288174.P11854269900429823359

/-! ## A288174.P4078166953726041885

`comp[n*A288173(A028310(n))]`
-/

namespace A288174.P4078166953726041885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288173 (A028310 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288174.P4078166953726041885

/-!
# A288175: Positions of 1 in A288173; complement of A288174.

The programs for A288175, there is no canonical definition to state claims against.
-/

/-! ## A288175.P7272315357374364802

`comp[A288174(1+n)-1]+1`
-/

namespace A288175.P7272315357374364802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288174 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288175.P7272315357374364802

/-! ## A288175.P16188336127860753139

`lt[0, A288173(n+1)]+1`
-/

namespace A288175.P16188336127860753139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288175.P16188336127860753139

/-! ## A288175.P7655468103311615344

`eq[1, A288173(1+n)]+1`
-/

namespace A288175.P7655468103311615344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288175.P7655468103311615344

/-! ## A288175.P8747336198711939042

`eq[1, A288173(n^n^C(2, n))]`
-/

namespace A288175.P8747336198711939042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (n ^ n ^ Nat.choose 2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288175.P8747336198711939042

/-! ## A288175.P11221174201750901748

`lt[0, A288173(A028310(n))]`
-/

namespace A288175.P11221174201750901748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288175.P11221174201750901748

/-! ## A288175.P1243962548679599726

`filter[A090964(n), A288173(#)]`
-/

namespace A288175.P1243962548679599726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P1243962548679599726

/-! ## A288175.P8334367471551317394

`filter[A092486(n), A288173(#)]`
-/

namespace A288175.P8334367471551317394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P8334367471551317394

/-! ## A288175.P10289976909805315701

`filter[A116966(n), A288173(#)]`
-/

namespace A288175.P10289976909805315701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P10289976909805315701

/-! ## A288175.P16932392505226994734

`filter[A133259(n), A288173(#)]`
-/

namespace A288175.P16932392505226994734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P16932392505226994734

/-! ## A288175.P4820151071898820299

`filter[A263449(n), A288173(#)]`
-/

namespace A288175.P4820151071898820299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P4820151071898820299

/-! ## A288175.P4598660084335677658

`filter[A271830(n), A288173(#)]`
-/

namespace A288175.P4598660084335677658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P4598660084335677658

/-! ## A288175.P10646287873627926885

`filter[A344180(n), A288173(#)]`
-/

namespace A288175.P10646287873627926885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P10646287873627926885

/-! ## A288175.P16278478098367232323

`A020725(eq[1, A288173(n+1)])`
-/

namespace A288175.P16278478098367232323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288175.P16278478098367232323

/-! ## A288175.P10010281839881288129

`filter[A014681(n+1), A288173(#)]`
-/

namespace A288175.P10010281839881288129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P10010281839881288129

/-! ## A288175.P9222679643598201946

`filter[A054027(n+1), A288173(#)]`
-/

namespace A288175.P9222679643598201946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P9222679643598201946

/-! ## A288175.P10208407058500978000

`filter[A055266(n+1), A288173(#)]`
-/

namespace A288175.P10208407058500978000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P10208407058500978000

/-! ## A288175.P7683317354452288876

`filter[A056699(n+1), A288173(#)]`
-/

namespace A288175.P7683317354452288876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P7683317354452288876

/-! ## A288175.P14276314975847018696

`filter[A063992(n+1), A288173(#)]`
-/

namespace A288175.P14276314975847018696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P14276314975847018696

/-! ## A288175.P2009136309238312105

`filter[A064429(n+1), A288173(#)]`
-/

namespace A288175.P2009136309238312105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288173 (f1 j).toNat = 1) n)

end

end A288175.P2009136309238312105

/-! ## A288175.P1730169373630546536

`eq[1, A288173(A000007(n)+n)]`
-/

namespace A288175.P1730169373630546536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288173 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288175.P1730169373630546536

/-!
# A288176: a(n) = 2*a(n-1) + 2*a(n-2) - 4*a(n-3) + a(n-4), where a(0) = 2, a(1) = 4, a(2) = 8, a(3) = 16.

The programs for A288176, the canonical program `A288176.P12898660067312382952` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288176 has offset 0).

The definition of A288176 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+2*a(n-2)-4*a(n-3)+a(n-4)` (program `A288176.P12898660067312382952`, by `A288176.P12898660067312382952.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288176.P9123279997714214450

`ogf((2-4x^2)/(1-2x-2x^2+4x^3-x^4))`
-/

namespace A288176.P9123279997714214450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -4] [1, -2, -2, 4, -1] n

end

end A288176.P9123279997714214450

namespace A288176

/-- `ogf((2-4x^2)/(1-2x-2x^2+4x^3-x^4))` -/
def P9123279997714214450.Spec : Prop :=
  ∀ n, P9123279997714214450.a n = A288176 n

/-- Found by the tactic `generating_function`. -/
theorem P9123279997714214450.correct : P9123279997714214450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288176, Nat.add_sub_cancel, A288176.P9123279997714214450.a, A288176.P12898660067312382952.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288176

/-! ## A288176.P12898660067312382952

`2*a(n-1)+2*a(n-2)-4*a(n-3)+a(n-4)` with `a(0)=2, a(1)=4, a(2)=8, a(3)=16`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288176

/-- `2*a(n-1)+2*a(n-2)-4*a(n-3)+a(n-4)` -/
def P12898660067312382952.Spec : Prop :=
  ∀ n, P12898660067312382952.a n = A288176 n

theorem P12898660067312382952.correct : P12898660067312382952.Spec := by
  intro n
  simp only [A288176]

end A288176

/-! ## A288176.P9953115853806134676

`2*∑[3*a(n-2)+a(n-1)-a(n-3)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A288176.P9953115853806134676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  3 * f1 (n - 2) + (f1 (n - 1) - f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288176.P9953115853806134676

namespace A288176

/-- `2*∑[3*a(n-2)+a(n-1)-a(n-3)]` -/
def P9953115853806134676.Spec : Prop :=
  ∀ n, P9953115853806134676.a n = A288176 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9953115853806134676.correct : P9953115853806134676.Spec := by
  sequence_tactic Tactics.keepers_merged [A288176] [A288176.P9953115853806134676.f1, A288176.P9953115853806134676.a, A288176.P12898660067312382952.a] []

end A288176

/-! ## A288176.P2218503776180300954

`∑[2*A307464(n)]`
-/

namespace A288176.P2218503776180300954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A307464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288176.P2218503776180300954

namespace A288176

/-- `∑[2*A307464(n)]` -/
def P2218503776180300954.Spec : Prop :=
  ∀ n, P2218503776180300954.a n = A288176 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2218503776180300954.correct : P2218503776180300954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288176] [A288176.P2218503776180300954.f1, A288176.P2218503776180300954.a, A288176.P12898660067312382952.a] [A307464, A307464.P12180593080635161911.a]

end A288176

/-! ## A288176.P17659095247471499316

`A307464(n+2)+1-A307464(n)`
-/

namespace A288176.P17659095247471499316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 (n + 2) + 1 - A307464 n

end

end A288176.P17659095247471499316

namespace A288176

/-- `A307464(n+2)+1-A307464(n)` -/
def P17659095247471499316.Spec : Prop :=
  ∀ n, P17659095247471499316.a n = A288176 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17659095247471499316.correct : P17659095247471499316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288176] [A288176.P17659095247471499316.a, A288176.P12898660067312382952.a] [A307464, A307464.P12180593080635161911.a]

end A288176

/-! ## A288176.P5333283452126480848

`∑[A307464(A028310(n))+A307464(n)]`
-/

namespace A288176.P5333283452126480848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 (A028310 n).toNat + A307464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288176.P5333283452126480848

namespace A288176

/-- `∑[A307464(A028310(n))+A307464(n)]` -/
def P5333283452126480848.Spec : Prop :=
  ∀ n, P5333283452126480848.a n = A288176 n

end A288176

/-! ## A288176.P13653068837520656675

`∑[A307464(A000007(n)+n)+A307464(n)]`
-/

namespace A288176.P13653068837520656675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 (A000007 n + (n : ℤ)).toNat + A307464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288176.P13653068837520656675

namespace A288176

/-- `∑[A307464(A000007(n)+n)+A307464(n)]` -/
def P13653068837520656675.Spec : Prop :=
  ∀ n, P13653068837520656675.a n = A288176 n

end A288176

/-!
# A288178: Sizes of largest chamber in an n X n lattice complex. Diagonal of table given in A288177.

The programs for A288178, there is no canonical definition to state claims against.
-/

/-! ## A288178.P14293259815045565835

`A130249(A111791(n+1)+A111703(n+1))`
-/

namespace A288178.P14293259815045565835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130249 (A111791 (n + 1) + A111703 (n + 1)).toNat

end

end A288178.P14293259815045565835

/-! ## A288178.P10003766096829394111

`A178047(A271346(n+1)+A099544(n+1))`
-/

namespace A288178.P10003766096829394111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178047 (A271346 (n + 1) + A099544 (n + 1)).toNat

end

end A288178.P10003766096829394111

/-! ## A288178.P652625068906392382

`A038605(A341357(n+1)+A090291(n+1))+1`
-/

namespace A288178.P652625068906392382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038605 (A341357 (n + 1) + A090291 (n + 1)).toNat + 1

end

end A288178.P652625068906392382

/-! ## A288178.P15794114406632815100

`A211675(A001221(3*n+2)+A000040(n+1))`
-/

namespace A288178.P15794114406632815100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211675 (A001221 (3 * n + 2) + A000040 (n + 1)).toNat

end

end A288178.P15794114406632815100

/-!
# A288179: Maximum number of vertices of any convex polygon formed in the middle square of the boundary by drawing the line segments connecting any two lattice points in an (2k+1) X (2k+1) lattice polygon.

The programs for A288179, there is no canonical definition to state claims against.
-/

/-! ## A288179.P9246176515914380209

`A102730(A049980(n+1)+A030511(n+3))`
-/

namespace A288179.P9246176515914380209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102730 (A049980 (n + 1) + A030511 (n + 3)).toNat

end

end A288179.P9246176515914380209

/-!
# A288180: Number of intersection points formed by drawing the line segments connecting any two lattice points of an n X m convex lattice polygon written as triangle T(n,m), n >= 1, 1 <= m <= n.

The programs for A288180, there is no canonical definition to state claims against.
-/

/-! ## A288180.P8483042597008885027

`A333278(n+1)+1-A288187(n+1)`
-/

namespace A288180.P8483042597008885027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333278 (n + 1) + (1 - A288187 (n + 1))

end

end A288180.P8483042597008885027

/-! ## A288180.P11525840069542991127

`A141310(A333278(n+1)-A288187(n+1))`
-/

namespace A288180.P11525840069542991127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A333278 (n + 1) - A288187 (n + 1)).toNat

end

end A288180.P11525840069542991127

/-! ## A288180.P10791054634729907277

`A004442(A333278(n+1)-A288187(n+1))`
-/

namespace A288180.P10791054634729907277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A333278 (n + 1) - A288187 (n + 1)).toNat

end

end A288180.P10791054634729907277

/-! ## A288180.P5612852809459345926

`A020725(A333278(n+1)-A288187(n+1))`
-/

namespace A288180.P5612852809459345926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A333278 (n + 1) - A288187 (n + 1)).toNat

end

end A288180.P5612852809459345926

/-! ## A288180.P18348211227960204205

`A065475(A333278(n+1)-A288187(n+1))`
-/

namespace A288180.P18348211227960204205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A333278 (n + 1) - A288187 (n + 1)).toNat

end

end A288180.P18348211227960204205

/-!
# A288181: Occurrence counts of chambers with maximum number of vertices in the chamber complex of an n X m lattice polygon as described in A288177, written as triangle T(n,m), n >= 1, 1 <= m <= n.

The programs for A288181, there is no canonical definition to state claims against.
-/

/-! ## A288181.P16701615628375008749

`lcm(2, A049649(abs((-2)^n+1)))`
-/

namespace A288181.P16701615628375008749
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A049649 |(-2) ^ n + 1|.toNat)

end

end A288181.P16701615628375008749

/-!
# A288184: Least odd number k such that the continued fraction for sqrt(k) has period n.

The programs for A288184, there is no canonical definition to state claims against.
-/

/-! ## A288184.P15300221074363817037

`A059800(n+1)-A010816((7*n+1)²)`
-/

namespace A288184.P15300221074363817037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059800 (n + 1) - A010816 ((7 * n + 1) ^ 2)

end

end A288184.P15300221074363817037

/-! ## A288184.P16349399806685534655

`A061397(A140814(n))+A059800(n+1)`
-/

namespace A288184.P16349399806685534655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (A140814 n).toNat + A059800 (n + 1)

end

end A288184.P16349399806685534655

/-! ## A288184.P16365072878352065674

`A126013(A059788(n+1))+A059800(n+1)`
-/

namespace A288184.P16365072878352065674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126013 (A059788 (n + 1)).toNat + A059800 (n + 1)

end

end A288184.P16365072878352065674

/-! ## A288184.P14202109306593245754

`A139171(A025065(n+2)*A059800(n+1))`
-/

namespace A288184.P14202109306593245754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139171 (A025065 (n + 2) * A059800 (n + 1)).toNat

end

end A288184.P14202109306593245754

/-! ## A288184.P12037217766210456933

`A061397(A140814(n))+A000040(A338785(n+1))`
-/

namespace A288184.P12037217766210456933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (A140814 n).toNat + A000040 (A338785 (n + 1)).toNat

end

end A288184.P12037217766210456933

/-!
# A288186: Numbers k such that the continued fractions for sqrt(k) and sqrt(k+1) have the same period.

The programs for A288186, there is no canonical definition to state claims against.
-/

/-! ## A288186.P12514227576359096006

`eq[A003285(n+2), A003285(n+1)]+1`
-/

namespace A288186.P12514227576359096006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A288186.P12514227576359096006

/-! ## A288186.P11061442380134155418

`eq[A067280(n+2), A067280(n+1)]+1`
-/

namespace A288186.P11061442380134155418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A288186.P11061442380134155418

/-! ## A288186.P6494927880877476296

`eq[A003285(A028310(n)), A097853(n+1)]`
-/

namespace A288186.P6494927880877476296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288186.P6494927880877476296

/-! ## A288186.P5558906632132013968

`eq[A003285(n+1), A003285(A000038(n)+n)]`
-/

namespace A288186.P5558906632132013968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288186.P5558906632132013968

/-! ## A288186.P3354544831546602477

`eq[A003285(A000007(n)+n), A097853(n+1)]`
-/

namespace A288186.P3354544831546602477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A000007 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288186.P3354544831546602477

/-! ## A288186.P7713353784821475605

`eq[A003285(A123108(2*n)), A097853(n+1)]`
-/

namespace A288186.P7713353784821475605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A123108 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288186.P7713353784821475605

/-!
# A288187: Triangle read by rows: T(n,m) (n >= m >= 1) = number of chambers (or regions) formed by drawing the line segments connecting any two of the (n+1) X (m+1) lattice points in an n X m lattice polygon.

The programs for A288187, there is no canonical definition to state claims against.
-/

/-! ## A288187.P17234367222146766641

`A333278(n+1)+1-A288180(n+1)`
-/

namespace A288187.P17234367222146766641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333278 (n + 1) + (1 - A288180 (n + 1))

end

end A288187.P17234367222146766641

/-! ## A288187.P10534383126525332897

`A333278(n+1)-A185048(A288180(n+1))`
-/

namespace A288187.P10534383126525332897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333278 (n + 1) - A185048 (A288180 (n + 1)).toNat

end

end A288187.P10534383126525332897

/-! ## A288187.P12357370911333377077

`A092486(A333278(n+1)-A288180(n+1))`
-/

namespace A288187.P12357370911333377077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 (A333278 (n + 1) - A288180 (n + 1)).toNat

end

end A288187.P12357370911333377077

/-! ## A288187.P1491002856768939093

`A014681(A333278(n+1)-A288180(n+1))`
-/

namespace A288187.P1491002856768939093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A333278 (n + 1) - A288180 (n + 1)).toNat

end

end A288187.P1491002856768939093

/-! ## A288187.P5595649805806077369

`A020725(A333278(n+1)-A288180(n+1))`
-/

namespace A288187.P5595649805806077369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A333278 (n + 1) - A288180 (n + 1)).toNat

end

end A288187.P5595649805806077369

/-!
# A288189: a(n) is the smallest composite number whose sum of prime divisors (with multiplicity) is divisible by prime(n).

The programs for A288189, there is no canonical definition to state claims against.
-/

/-! ## A288189.P8600904467164645103

`A001747(n+1)*A007421(A000110(n))`
-/

namespace A288189.P8600904467164645103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 1) * A007421 (A000110 n).toNat

end

end A288189.P8600904467164645103

/-! ## A288189.P7820435984420403062

`A008578(n+1)*A074803(A074788(n+1))`
-/

namespace A288189.P7820435984420403062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) * A074803 (A074788 (n + 1)).toNat

end

end A288189.P7820435984420403062

/-! ## A288189.P948619084460384284

`A008578(n+1)*A153727(A006035(n+1))`
-/

namespace A288189.P948619084460384284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) * A153727 (A006035 (n + 1)).toNat

end

end A288189.P948619084460384284

/-!
# A288190: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 429", based on the 5-celled von Neumann neighborhood.

The programs for A288190, there is no canonical definition to state claims against.
-/

/-! ## A288190.P3786576287672443327

`A287507(xor(1, abs(n-1)))`
-/

namespace A288190.P3786576287672443327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287507 (Int.xor 1 |(n : ℤ) - 1|).toNat

end

end A288190.P3786576287672443327

/-! ## A288190.P5637876959420905680

`A007088(A288192(n))`
-/

namespace A288190.P5637876959420905680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288192 n).toNat

end

end A288190.P5637876959420905680

/-!
# A288191: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 429", based on the 5-celled von Neumann neighborhood.

The programs for A288191, there is no canonical definition to state claims against.
-/

/-! ## A288191.P15659135250667372568

`A007088(A288193(n))`
-/

namespace A288191.P15659135250667372568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288193 n).toNat

end

end A288191.P15659135250667372568

/-! ## A288191.P2818954741715958066

`A185544(2*A288193(n))`
-/

namespace A288191.P2818954741715958066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288193 n).toNat

end

end A288191.P2818954741715958066

/-!
# A288192: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 429", based on the 5-celled von Neumann neighborhood.

The programs for A288192, there is no canonical definition to state claims against.
-/

/-! ## A288192.P4094214070531315634

`A287509(xor(1, n-a(2%n)))` with `a(0)=1`
-/

namespace A288192.P4094214070531315634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A287509 (Int.xor 1 ((n : ℤ) - a (2 % n))).toNat

end

end A288192.P4094214070531315634

/-!
# A288193: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 429", based on the 5-celled von Neumann neighborhood.

The programs for A288193, there is no canonical definition to state claims against.
-/

/-! ## A288193.P15092294696216477772

`and(A005408(A285543(n)), A285547(n))`
-/

namespace A288193.P15092294696216477772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005408 (A285543 n).toNat) (A285547 n)

end

end A288193.P15092294696216477772

/-! ## A288193.P5565693114049747812

`and(A005408(A285563(n)), A285547(n))`
-/

namespace A288193.P5565693114049747812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005408 (A285563 n).toNat) (A285547 n)

end

end A288193.P5565693114049747812

/-!
# A288194: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 430", based on the 5-celled von Neumann neighborhood.

The programs for A288194, the canonical program `A288194.P11979238916523902207` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288194 has offset 0).

The definition of A288194 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288194.P11979238916523902207

`A286863(n)-a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288194

/-- `A286863(n)-a(n-1)` -/
def P11979238916523902207.Spec : Prop :=
  ∀ n, P11979238916523902207.a n = A288194 n

theorem P11979238916523902207.correct : P11979238916523902207.Spec := by
  intro n
  simp only [A288194]

end A288194

/-! ## A288194.P5929046501879978815

`and(A286863(n), A288196(5*n))`
-/

namespace A288194.P5929046501879978815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A286863 n) (A288196 (5 * n))

end

end A288194.P5929046501879978815

namespace A288194

/-- `and(A286863(n), A288196(5*n))` -/
def P5929046501879978815.Spec : Prop :=
  ∀ n, P5929046501879978815.a n = A288194 n

end A288194

/-! ## A288194.P7631382742272941756

`and(A280173(A008486(n)), A286863(n))`
-/

namespace A288194.P7631382742272941756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A280173 (A008486 n).toNat) (A286863 n)

end

end A288194.P7631382742272941756

namespace A288194

/-- `and(A280173(A008486(n)), A286863(n))` -/
def P7631382742272941756.Spec : Prop :=
  ∀ n, P7631382742272941756.a n = A288194 n

end A288194

/-! ## A288194.P14980141852420376473

`gcd(A286863(n)-A011629(n²), n%2)`
-/

namespace A288194.P14980141852420376473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A286863 n - A011629 (n ^ 2)) ((n % 2 : ℕ) : ℤ)

end

end A288194.P14980141852420376473

namespace A288194

/-- `gcd(A286863(n)-A011629(n²), n%2)` -/
def P14980141852420376473.Spec : Prop :=
  ∀ n, (P14980141852420376473.a n : ℤ) = A288194 n

end A288194

/-! ## A288194.P8635316181121514143

`gcd(A280410(n)-A290860(n), A277929(n))`
-/

namespace A288194.P8635316181121514143
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A280410 n - A290860 n) (A277929 n)

end

end A288194.P8635316181121514143

namespace A288194

/-- `gcd(A280410(n)-A290860(n), A277929(n))` -/
def P8635316181121514143.Spec : Prop :=
  ∀ n, (P8635316181121514143.a n : ℤ) = A288194 n

end A288194

/-! ## A288194.P18274988997431339558

`gcd(A290860(n)-A280410(n), A277936(n))`
-/

namespace A288194.P18274988997431339558
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A290860 n - A280410 n) (A277936 n)

end

end A288194.P18274988997431339558

namespace A288194

/-- `gcd(A290860(n)-A280410(n), A277936(n))` -/
def P18274988997431339558.Spec : Prop :=
  ∀ n, (P18274988997431339558.a n : ℤ) = A288194 n

end A288194

/-!
# A288195: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 430", based on the 5-celled von Neumann neighborhood.

The programs for A288195, there is no canonical definition to state claims against.
-/

/-! ## A288195.P6965923427323897182

`A007088(A288197(n))`
-/

namespace A288195.P6965923427323897182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288197 n).toNat

end

end A288195.P6965923427323897182

/-!
# A288196: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 430", based on the 5-celled von Neumann neighborhood.

The programs for A288196, the canonical program `A288196.P410680095994228574` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288196 has offset 0).

The definition of A288196 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288196.P410680095994228574

`A286865(n)-a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288196

/-- `A286865(n)-a(n-1)` -/
def P410680095994228574.Spec : Prop :=
  ∀ n, P410680095994228574.a n = A288196 n

theorem P410680095994228574.correct : P410680095994228574.Spec := by
  intro n
  simp only [A288196]

end A288196

/-! ## A288196.P15999140563931902259

`gcd(1-A290862(n), A277929(n))`
-/

namespace A288196.P15999140563931902259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A290862 n) (A277929 n)

end

end A288196.P15999140563931902259

namespace A288196

/-- `gcd(1-A290862(n), A277929(n))` -/
def P15999140563931902259.Spec : Prop :=
  ∀ n, (P15999140563931902259.a n : ℤ) = A288196 n

end A288196

/-! ## A288196.P10057961527015149849

`gcd(A290862(n)-1, A277936(n))`
-/

namespace A288196.P10057961527015149849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A290862 n - 1) (A277936 n)

end

end A288196.P10057961527015149849

namespace A288196

/-- `gcd(A290862(n)-1, A277936(n))` -/
def P10057961527015149849.Spec : Prop :=
  ∀ n, (P10057961527015149849.a n : ℤ) = A288196 n

end A288196

/-! ## A288196.P14488917694128149196

`xor(1, A290862(n)%A290863(n))`
-/

namespace A288196.P14488917694128149196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.tmod (A290862 n) (A290863 n))

end

end A288196.P14488917694128149196

namespace A288196

/-- `xor(1, A290862(n)%A290863(n))` -/
def P14488917694128149196.Spec : Prop :=
  ∀ n, P14488917694128149196.a n = A288196 n

end A288196

/-! ## A288196.P8446985839914826383

`A126646(n)%A289268(A028310(n))`
-/

namespace A288196.P8446985839914826383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126646 n) (A289268 (A028310 n).toNat)

end

end A288196.P8446985839914826383

namespace A288196

/-- `A126646(n)%A289268(A028310(n))` -/
def P8446985839914826383.Spec : Prop :=
  ∀ n, P8446985839914826383.a n = A288196 n

end A288196

/-! ## A288196.P11210803338931870943

`A000007(n)+A126646(n)-A289268(n)`
-/

namespace A288196.P11210803338931870943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A126646 n - A289268 n)

end

end A288196.P11210803338931870943

namespace A288196

/-- `A000007(n)+A126646(n)-A289268(n)` -/
def P11210803338931870943.Spec : Prop :=
  ∀ n, P11210803338931870943.a n = A288196 n

end A288196

/-! ## A288196.P7441716118543097531

`and(A280173(n), A286865(n))`
-/

namespace A288196.P7441716118543097531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A280173 n) (A286865 n)

end

end A288196.P7441716118543097531

namespace A288196

/-- `and(A280173(n), A286865(n))` -/
def P7441716118543097531.Spec : Prop :=
  ∀ n, P7441716118543097531.a n = A288196 n

end A288196

/-!
# A288197: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 430", based on the 5-celled von Neumann neighborhood.

The programs for A288197, there is no canonical definition to state claims against.
-/

/-! ## A288197.P9294353765571719111

`and(-A289370(n), A095121(n))`
-/

namespace A288197.P9294353765571719111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A289370 n) (A095121 n)

end

end A288197.P9294353765571719111

/-! ## A288197.P2888193530549171946

`and(-A289370(n), A286866(n))`
-/

namespace A288197.P2888193530549171946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A289370 n) (A286866 n)

end

end A288197.P2888193530549171946

/-! ## A288197.P16687285722559359528

`and(or(1, A166920(n)), A286866(n))`
-/

namespace A288197.P16687285722559359528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Int.lor 1 (A166920 n)) (A286866 n)

end

end A288197.P16687285722559359528

/-! ## A288197.P12888758785143210457

`xor(record[A324821(n+1)], A289370(n))`
-/

namespace A288197.P12888758785143210457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A289370 n)

end

end A288197.P12888758785143210457

/-! ## A288197.P8134784016157965788

`A290863(n)-A051049(n)%A126646(n)`
-/

namespace A288197.P8134784016157965788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290863 n - Int.tmod (A051049 n) (A126646 n)

end

end A288197.P8134784016157965788

/-! ## A288197.P438071692497125668

`and(A290863(n)-A000225(n), A290863(n))`
-/

namespace A288197.P438071692497125668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290863 n - A000225 n) (A290863 n)

end

end A288197.P438071692497125668

/-! ## A288197.P17724698532112029371

`and(A280173(n), A286866(n))`
-/

namespace A288197.P17724698532112029371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A280173 n) (A286866 n)

end

end A288197.P17724698532112029371

/-! ## A288197.P2166864973073218835

`and(A201630(n)-1, A290863(n))`
-/

namespace A288197.P2166864973073218835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A201630 n - 1) (A290863 n)

end

end A288197.P2166864973073218835

/-!
# A288198: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 433", based on the 5-celled von Neumann neighborhood.

The programs for A288198, there is no canonical definition to state claims against.
-/

/-! ## A288198.P1249452944580673567

`A007088(A288201(n))`
-/

namespace A288198.P1249452944580673567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288201 n).toNat

end

end A288198.P1249452944580673567

/-! ## A288198.P17173113306714938768

`A185544(2*A288201(n))`
-/

namespace A288198.P17173113306714938768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288201 n).toNat

end

end A288198.P17173113306714938768

