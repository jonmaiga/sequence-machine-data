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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A106302: Period of the Fibonacci 3-step sequence A000073 mod prime(n).

The programs for A106302, there is no canonical definition to state claims against.
-/

/-! ## A106302.P15496289005724751812

`A046738(A000040(n+1))`
-/

namespace A106302.P15496289005724751812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046738 (A000040 (n + 1)).toNat

end

end A106302.P15496289005724751812

/-! ## A106302.P10390185391320175152

`A046738(Δ[A007504(n)])`
-/

namespace A106302.P10390185391320175152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046738 (f1 (n + 1) - f1 n).toNat

end

end A106302.P10390185391320175152

/-! ## A106302.P16278583560112771722

`A046738(p?[comp[n²]])`
-/

namespace A106302.P16278583560112771722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046738 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A106302.P16278583560112771722

/-! ## A106302.P12238889313217202806

`A046734(A100484(n+1))`
-/

namespace A106302.P12238889313217202806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046734 (A100484 (n + 1)).toNat

end

end A106302.P12238889313217202806

/-! ## A106302.P12172750547737026837

`A154753(n+1)*A154754(n+1)`
-/

namespace A106302.P12172750547737026837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154753 (n + 1) * A154754 (n + 1)

end

end A106302.P12172750547737026837

/-!
# A106303: Period of the Fibonacci 5-step sequence A001591 mod n.

The programs for A106303, there is no canonical definition to state claims against.
-/

/-! ## A106303.P11003633863571211238

`A106297(lcm(2, n)+n%2+1)`
-/

namespace A106303.P11003633863571211238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106297 (Nat.lcm 2 n + n % 2 + 1)

end

end A106303.P11003633863571211238

/-! ## A106303.P16408297512973321287

`A106297(2*(n+1))`
-/

namespace A106303.P16408297512973321287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106297 (2 * (n + 1))

end

end A106303.P16408297512973321287

/-!
# A106304: Period of the Fibonacci 5-step sequence A001591 mod prime(n).

The programs for A106304, there is no canonical definition to state claims against.
-/

/-! ## A106304.P9275466211517525450

`A106303(A000040(n+1))`
-/

namespace A106304.P9275466211517525450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106303 (A000040 (n + 1)).toNat

end

end A106304.P9275466211517525450

/-! ## A106304.P16713858371748615530

`A106298(n+1)+C(5, A008458(n))`
-/

namespace A106304.P16713858371748615530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106298 (n + 1) + (Nat.choose 5 (A008458 n).toNat : ℤ)

end

end A106304.P16713858371748615530

/-! ## A106304.P1668301828141794353

`A318382(comp[∑[n]]-n)+A106298(n+1)`
-/

namespace A106304.P1668301828141794353
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318382 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - n) + A106298 (n + 1)

end

end A106304.P1668301828141794353

/-! ## A106304.P1264084600560094337

`A106298(n+1)*A106303(ceil(2/(n+1)))`
-/

namespace A106304.P1264084600560094337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106298 (n + 1) * A106303 ⌈2 / (n + 1 : ℚ)⌉.toNat

end

end A106304.P1264084600560094337

/-! ## A106304.P13254497507231128675

`A339579(11*n+12)!*A106298(n+1)`
-/

namespace A106304.P13254497507231128675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A339579 (11 * n + 12)).toNat : ℤ) * A106298 (n + 1)

end

end A106304.P13254497507231128675

/-! ## A106304.P6440086790687643977

`A106298(n+1)+5*A046810(3*(n+1))`
-/

namespace A106304.P6440086790687643977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106298 (n + 1) + 5 * A046810 (3 * (n + 1))

end

end A106304.P6440086790687643977

/-! ## A106304.P9556905161851913559

`A027642(A088732(n))*A106298(n+1)`
-/

namespace A106304.P9556905161851913559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 (A088732 n).toNat * A106298 (n + 1)

end

end A106304.P9556905161851913559

/-! ## A106304.P13460717302711624647

`A004016(A151909(n))*A106298(n+1)`
-/

namespace A106304.P13460717302711624647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (A151909 n).toNat * A106298 (n + 1)

end

end A106304.P13460717302711624647

/-! ## A106304.P15535756025574062931

`A001769(A049283(2*n+1))*A106298(n+1)`
-/

namespace A106304.P15535756025574062931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001769 (A049283 (2 * n + 1)).toNat * A106298 (n + 1)

end

end A106304.P15535756025574062931

/-!
# A106305: Divisors of 10^14 - 1.

The programs for A106305, there is no canonical definition to state claims against.
-/

/-! ## A106305.P14942238255214379879

`or(A027894(n+1), A339170(A229521(n+1)))`
-/

namespace A106305.P14942238255214379879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A027894 (n + 1)) (A339170 (A229521 (n + 1)).toNat)

end

end A106305.P14942238255214379879

/-!
# A106306: Primes that yield a simple orbit structure in 2-step recursions.

The programs for A106306, there is no canonical definition to state claims against.
-/

/-! ## A106306.P15250025621319393302

`eq[2, A015135(n+1)]+1`
-/

namespace A106306.P15250025621319393302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A106306.P15250025621319393302

/-! ## A106306.P8597019052041873081

`eq[2, A015135(A028310(n))]`
-/

namespace A106306.P8597019052041873081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A106306.P8597019052041873081

/-! ## A106306.P14694745248588637771

`A020725(eq[2, A015135(n+1)])`
-/

namespace A106306.P14694745248588637771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106306.P14694745248588637771

/-! ## A106306.P5489771008574289173

`A059843(eq[2, A015135(n+1)])`
-/

namespace A106306.P5489771008574289173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059843 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106306.P5489771008574289173

/-! ## A106306.P2892604725105981479

`A141310(eq[2, A015135(n+1)])`
-/

namespace A106306.P2892604725105981479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106306.P2892604725105981479

/-! ## A106306.P5617848003282133761

`eq[2, A015135(A123108(2*n))]`
-/

namespace A106306.P5617848003282133761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A106306.P5617848003282133761

/-! ## A106306.P8282722774707913880

`eq[2, A015135(A000007(n)+n)]`
-/

namespace A106306.P8282722774707913880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A106306.P8282722774707913880

/-!
# A106307: Primes that yield a simple orbit structure in 3-step recursions.

The programs for A106307, there is no canonical definition to state claims against.
-/

/-! ## A106307.P12018705504253225210

`∪[A106282(n+1), A228599(A291451(3*n+2))]`
-/

namespace A106307.P12018705504253225210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106282 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228599 (A291451 (3 * n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A106307.P12018705504253225210

/-!
# A106308: Primes that yield a simple orbit structure in 4-step recursions.

The programs for A106308, there is no canonical definition to state claims against.
-/

/-! ## A106308.P11388430691415729497

`eq[2, A106289(n+1)]+1`
-/

namespace A106308.P11388430691415729497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106289 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A106308.P11388430691415729497

/-! ## A106308.P16745259039575910619

`eq[2, A106289(A028310(n))]`
-/

namespace A106308.P16745259039575910619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106289 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A106308.P16745259039575910619

/-! ## A106308.P16568754877161143645

`A020725(eq[2, A106289(n+1)])`
-/

namespace A106308.P16568754877161143645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106308.P16568754877161143645

/-! ## A106308.P5362481679058047894

`A092067(eq[2, A106289(n+1)])`
-/

namespace A106308.P5362481679058047894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092067 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106308.P5362481679058047894

/-! ## A106308.P14124667757547978250

`A141310(eq[2, A106289(n+1)])`
-/

namespace A106308.P14124667757547978250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106308.P14124667757547978250

/-!
# A106309: Primes p such that for all initial conditions (x(0),x(1),x(2),x(3),x(4)) in [0..p-1]^5 except [0,0,0,0,0], the 5-step recurrence x(k) = x(k-1) + x(k-2) + x(k-3) + x(k-4) + x(k-5) (mod p) has the same period.

The programs for A106309, there is no canonical definition to state claims against.
-/

/-! ## A106309.P3331658692807878239

`A141639(A084092(n+1))`
-/

namespace A106309.P3331658692807878239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141639 (A084092 (n + 1)).toNat

end

end A106309.P3331658692807878239

/-! ## A106309.P8173234196399238898

`A032529(A081549(n+2))`
-/

namespace A106309.P8173234196399238898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032529 (A081549 (n + 2)).toNat

end

end A106309.P8173234196399238898

/-! ## A106309.P4638621860416245544

`eq[A222230(n), A328298(n+3)]`
-/

namespace A106309.P4638621860416245544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222230 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328298 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A106309.P4638621860416245544

/-! ## A106309.P9840470130572131497

`∩[A106284(n+1), A178096(n+1)]`
-/

namespace A106309.P9840470130572131497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106284 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106309.P9840470130572131497

/-!
# A106313: Differences between the prime-counting function and Gauss's approximation for number of primes < 10^n.

The programs for A106313, there is no canonical definition to state claims against.
-/

/-! ## A106313.P7444377451615281490

`A190802(n+1)-A006880(n+1)`
-/

namespace A106313.P7444377451615281490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190802 (n + 1) - A006880 (n + 1)

end

end A106313.P7444377451615281490

/-! ## A106313.P11752770615960223084

`A057752(1+n)-1`
-/

namespace A106313.P11752770615960223084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057752 (1 + n) - 1

end

end A106313.P11752770615960223084

/-! ## A106313.P8281822598654759750

`record[A057752(A038568(n))-1]`
-/

namespace A106313.P8281822598654759750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057752 (A038568 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106313.P8281822598654759750

/-! ## A106313.P17879761500951811553

`record[A057752(A193739(n))-1]`
-/

namespace A106313.P17879761500951811553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057752 (A193739 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106313.P17879761500951811553

/-!
# A106314: Triangle T(n,k) composed of the squares min(n,k)^2.

The programs for A106314, the canonical program `A106314.P15491378883024418281` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106314 has offset 1).

The definition of A106314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106314.P15598228337027541120

`(sqrt(T(n-2,k-1))+1)²` with `a(0)=1`
-/

namespace A106314.P15598228337027541120
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (Real.sqrt (SequenceMachineLib.triUp2Left a n) + 1) ^ 2

end

end A106314.P15598228337027541120

namespace A106314

/-- `(sqrt(T(n-2,k-1))+1)²` -/
def P15598228337027541120.Spec : Prop :=
  ∀ n, P15598228337027541120.a n = (A106314 (n + 1) : ℝ)

end A106314

/-! ## A106314.P11610434239808027263

`(1+root(T(n-2,k-1), 2))²` with `a(0)=1`
-/

namespace A106314.P11610434239808027263
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (1 + SequenceMachineLib.triUp2Left a n ^ (1 / (2 : ℝ))) ^ 2

end

end A106314.P11610434239808027263

namespace A106314

/-- `(1+root(T(n-2,k-1), 2))²` -/
def P11610434239808027263.Spec : Prop :=
  ∀ n, P11610434239808027263.a n = (A106314 (n + 1) : ℝ)

end A106314

/-! ## A106314.P15159516419624145534

`(sqrt(T(n-2,k-1))+1)^2` with `a(0)=1`
-/

namespace A106314.P15159516419624145534
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (Real.sqrt (SequenceMachineLib.triUp2Left a n) + 1) ^ 2

end

end A106314.P15159516419624145534

namespace A106314

/-- `(sqrt(T(n-2,k-1))+1)^2` -/
def P15159516419624145534.Spec : Prop :=
  ∀ n, P15159516419624145534.a n = (A106314 (n + 1) : ℝ)

end A106314

/-! ## A106314.P3011886329969075922

`(col(2*T(n-2,k-1))+1)²` with `a(0)=1`
-/

namespace A106314.P3011886329969075922
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol (2 * SequenceMachineLib.triUp2Left a n) + 1) ^ 2

end

end A106314.P3011886329969075922

namespace A106314

/-- `(col(2*T(n-2,k-1))+1)²` -/
def P3011886329969075922.Spec : Prop :=
  ∀ n, (P3011886329969075922.a n : ℤ) = A106314 (n + 1)

end A106314

/-! ## A106314.P3619526375837514433

`row(∑{#}[1+T(n-2,k-1), #])²` with `a(0)=1`
-/

namespace A106314.P3619526375837514433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ k ∈ Finset.range (f1 n + 1), k) ^ 2

end

end A106314.P3619526375837514433

namespace A106314

/-- `row(∑{#}[1+T(n-2,k-1), #])²` -/
def P3619526375837514433.Spec : Prop :=
  ∀ n, (P3619526375837514433.a n : ℤ) = A106314 (n + 1)

end A106314

/-! ## A106314.P6058647209554494143

`(1+T(n-2,k-1)^(1/2))²` with `a(0)=1`
-/

namespace A106314.P6058647209554494143
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (1 + SequenceMachineLib.triUp2Left a n ^ ((1 : ℚ) / 2 : ℝ)) ^ 2

end

end A106314.P6058647209554494143

namespace A106314

/-- `(1+T(n-2,k-1)^(1/2))²` -/
def P6058647209554494143.Spec : Prop :=
  ∀ n, P6058647209554494143.a n = (A106314 (n + 1) : ℝ)

end A106314

/-! ## A106314.P448004168795680736

`(floor(sqrt((T(n-1,k)+T(n-1,k-1))/2))+1)²` with `a(0)=1`
-/

namespace A106314.P448004168795680736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (⌊Real.sqrt ((SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n : ℚ) / 2 : ℝ)⌋ + 1) ^ 2

end

end A106314.P448004168795680736

namespace A106314

/-- `(floor(sqrt((T(n-1,k)+T(n-1,k-1))/2))+1)²` -/
def P448004168795680736.Spec : Prop :=
  ∀ n, P448004168795680736.a n = A106314 (n + 1)

end A106314

/-! ## A106314.P1791959374023170810

`(col(∑{#}[1+T(n-2,k-1), #]-1)+1)²` with `a(0)=1`
-/

namespace A106314.P1791959374023170810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (((∑ k ∈ Finset.range (f1 n + 1), k : ℕ) : ℤ) - 1).toNat + 1) ^ 2

end

end A106314.P1791959374023170810

namespace A106314

/-- `(col(∑{#}[1+T(n-2,k-1), #]-1)+1)²` -/
def P1791959374023170810.Spec : Prop :=
  ∀ n, (P1791959374023170810.a n : ℤ) = A106314 (n + 1)

end A106314

/-! ## A106314.P16373479755672492094

`(val(2^(row(n)-col(n))*3^col(n), 6)+1)²`
-/

namespace A106314.P16373479755672492094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ))).toNat 6 + 1) ^ 2

end

end A106314.P16373479755672492094

namespace A106314

/-- `(val(2^(row(n)-col(n))*3^col(n), 6)+1)²` -/
def P16373479755672492094.Spec : Prop :=
  ∀ n, (P16373479755672492094.a n : ℤ) = A106314 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16373479755672492094.correct : P16373479755672492094.Spec := by
  intro n
  simp only [A106314, Nat.add_sub_cancel, A106314.P16373479755672492094.a, A106314.P15491378883024418281.a, A036561, A036561.P15934191307956815672.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A106314

/-! ## A106314.P14824371458558068344

`(val(2^(row(n)-col(n))*3^col(n), 6)+1)^2`
-/

namespace A106314.P14824371458558068344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ))).toNat 6 + 1) ^ 2

end

end A106314.P14824371458558068344

namespace A106314

/-- `(val(2^(row(n)-col(n))*3^col(n), 6)+1)^2` -/
def P14824371458558068344.Spec : Prop :=
  ∀ n, (P14824371458558068344.a n : ℤ) = A106314 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14824371458558068344.correct : P14824371458558068344.Spec := by
  intro n
  simp only [A106314, Nat.add_sub_cancel, A106314.P14824371458558068344.a, A106314.P15491378883024418281.a, A036561, A036561.P15934191307956815672.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A106314

/-! ## A106314.P2073897646551252785

`A368941(T(n-2,k-1))²` with `a(0)=1`
-/

namespace A106314.P2073897646551252785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A368941 (SequenceMachineLib.triUp2Left a n).toNat ^ 2

end

end A106314.P2073897646551252785

namespace A106314

/-- `A368941(T(n-2,k-1))²` -/
def P2073897646551252785.Spec : Prop :=
  ∀ n, P2073897646551252785.a n = A106314 (n + 1)

end A106314

/-! ## A106314.P8638521123890493999

`A003983(1+n)²`
-/

namespace A106314.P8638521123890493999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (1 + n) ^ 2

end

end A106314.P8638521123890493999

namespace A106314

/-- `A003983(1+n)²` -/
def P8638521123890493999.Spec : Prop :=
  ∀ n, P8638521123890493999.a n = A106314 (n + 1)

end A106314

/-! ## A106314.P12241526411784105475

`(1+A004197(n))²`
-/

namespace A106314.P12241526411784105475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A004197 n) ^ 2

end

end A106314.P12241526411784105475

namespace A106314

/-- `(1+A004197(n))²` -/
def P12241526411784105475.Spec : Prop :=
  ∀ n, P12241526411784105475.a n = A106314 (n + 1)

end A106314

/-! ## A106314.P9099399352962887974

`A168281(n+1)/2`
-/

namespace A106314.P9099399352962887974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168281 (n + 1) : ℚ) / 2

end

end A106314.P9099399352962887974

namespace A106314

/-- `A168281(n+1)/2` -/
def P9099399352962887974.Spec : Prop :=
  ∀ n, P9099399352962887974.a n = (A106314 (n + 1) : ℚ)

end A106314

/-! ## A106314.P12859692179735415035

`log2(A143086(n)+1)²`
-/

namespace A106314.P12859692179735415035
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A143086 n + 1 : ℝ) ^ 2

end

end A106314.P12859692179735415035

namespace A106314

/-- `log2(A143086(n)+1)²` -/
def P12859692179735415035.Spec : Prop :=
  ∀ n, P12859692179735415035.a n = (A106314 (n + 1) : ℝ)

end A106314

/-! ## A106314.P10506953020561780216

`(log2(A144464(n))+1)²`
-/

namespace A106314.P10506953020561780216
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.logb 2 (A144464 n : ℝ) + 1) ^ 2

end

end A106314.P10506953020561780216

namespace A106314

/-- `(log2(A144464(n))+1)²` -/
def P10506953020561780216.Spec : Prop :=
  ∀ n, P10506953020561780216.a n = (A106314 (n + 1) : ℝ)

end A106314

/-! ## A106314.P15491378883024418281

`(val(A036561(n), 6)+1)²`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A106314

/-- `(val(A036561(n), 6)+1)²` -/
def P15491378883024418281.Spec : Prop :=
  ∀ n, (P15491378883024418281.a n : ℤ) = A106314 (n + 1)

theorem P15491378883024418281.correct : P15491378883024418281.Spec := by
  intro n
  simp only [A106314, Nat.add_sub_cancel]

end A106314

/-! ## A106314.P16193560214442972638

`ceil(A157454(n+1)/2)²`
-/

namespace A106314.P16193560214442972638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157454 (n + 1) : ℚ) / 2⌉ ^ 2

end

end A106314.P16193560214442972638

namespace A106314

/-- `ceil(A157454(n+1)/2)²` -/
def P16193560214442972638.Spec : Prop :=
  ∀ n, P16193560214442972638.a n = A106314 (n + 1)

end A106314

/-! ## A106314.P7424111536160331667

`(A051125(n+1)-(∑[char[∑[n]]]+1))²`
-/

namespace A106314.P7424111536160331667
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051125 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)) ^ 2

end

end A106314.P7424111536160331667

namespace A106314

/-- `(A051125(n+1)-(∑[char[∑[n]]]+1))²` -/
def P7424111536160331667.Spec : Prop :=
  ∀ n, P7424111536160331667.a n = A106314 (n + 1)

end A106314

/-! ## A106314.P5916327210400479997

`A008621(A115281(n))²`
-/

namespace A106314.P5916327210400479997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A115281 n).toNat ^ 2

end

end A106314.P5916327210400479997

namespace A106314

/-- `A008621(A115281(n))²` -/
def P5916327210400479997.Spec : Prop :=
  ∀ n, P5916327210400479997.a n = A106314 (n + 1)

end A106314

/-!
# A106315: Harmonic residue of n.

The programs for A106315, the canonical program `A106315.P6417438308466386050` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106315 has offset 1).

The definition of A106315 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A106315.anchor (n : ℕ) (hn : 1 ≤ n) : A106315 n = ((n * n.divisors.card % ∑ d ∈ n.divisors, d : ℕ) : ℤ)` in `Proof.A106.A106315`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A106315.P4004196697983808007

`A038040(n+1)-A000203(n+1)*A240471(n+1)`
-/

namespace A106315.P4004196697983808007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - A000203 (n + 1) * A240471 (n + 1)

end

end A106315.P4004196697983808007

namespace A106315

/-- `A038040(n+1)-A000203(n+1)*A240471(n+1)` -/
def P4004196697983808007.Spec : Prop :=
  ∀ n, P4004196697983808007.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P257503382509371447

`∑{d}[1+n, #+n+1]%∑{d}[n+1, #]`
-/

namespace A106315.P257503382509371447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), (d + (n + 1))) % (∑ d ∈ Nat.divisors (f2 n), d)

end

end A106315.P257503382509371447

namespace A106315

/-- `∑{d}[1+n, #+n+1]%∑{d}[n+1, #]` -/
def P257503382509371447.Spec : Prop :=
  ∀ n, (P257503382509371447.a n : ℤ) = A106315 (n + 1)

end A106315

/-! ## A106315.P14740807318456613467

`A038040(n+1)%∑{d}[n+1, #]`
-/

namespace A106315.P14740807318456613467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038040 (n + 1)) ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A106315.P14740807318456613467

namespace A106315

/-- `A038040(n+1)%∑{d}[n+1, #]` -/
def P14740807318456613467.Spec : Prop :=
  ∀ n, P14740807318456613467.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P5077285660226231475

`A152211(n+1)%∑{d}[n+1, #]`
-/

namespace A106315.P5077285660226231475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152211 (n + 1)) ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A106315.P5077285660226231475

namespace A106315

/-- `A152211(n+1)%∑{d}[n+1, #]` -/
def P5077285660226231475.Spec : Prop :=
  ∀ n, P5077285660226231475.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P11388760629163795000

`∑{d}[1+n, #+n+1]%A000203(n+1)`
-/

namespace A106315.P11388760629163795000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ d ∈ Nat.divisors (f1 n), (d + (n + 1)) : ℕ) : ℤ) (A000203 (n + 1))

end

end A106315.P11388760629163795000

namespace A106315

/-- `∑{d}[1+n, #+n+1]%A000203(n+1)` -/
def P11388760629163795000.Spec : Prop :=
  ∀ n, P11388760629163795000.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P15432596403388110515

`A038040(n+1)%Δ[A160664(n)]`
-/

namespace A106315.P15432596403388110515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038040 (n + 1)) (f1 (n + 1) - f1 n)

end

end A106315.P15432596403388110515

namespace A106315

/-- `A038040(n+1)%Δ[A160664(n)]` -/
def P15432596403388110515.Spec : Prop :=
  ∀ n, P15432596403388110515.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P16027176477760912905

`A094471(n+1)%A000203(n+1)`
-/

namespace A106315.P16027176477760912905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094471 (n + 1)) (A000203 (n + 1))

end

end A106315.P16027176477760912905

namespace A106315

/-- `A094471(n+1)%A000203(n+1)` -/
def P16027176477760912905.Spec : Prop :=
  ∀ n, P16027176477760912905.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P4612121300674032430

`A152211(n+1)%A000203(n+1)`
-/

namespace A106315.P4612121300674032430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152211 (n + 1)) (A000203 (n + 1))

end

end A106315.P4612121300674032430

namespace A106315

/-- `A152211(n+1)%A000203(n+1)` -/
def P4612121300674032430.Spec : Prop :=
  ∀ n, P4612121300674032430.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P642092549724502313

`((n+1)*A000005(n+1))%A000203(n+1)`
-/

namespace A106315.P642092549724502313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1 : ℤ) * A000005 (n + 1)) (A000203 (n + 1))

end

end A106315.P642092549724502313

namespace A106315

/-- `((n+1)*A000005(n+1))%A000203(n+1)` -/
def P642092549724502313.Spec : Prop :=
  ∀ n, P642092549724502313.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P1849119815383405534

`((1-A049820(n+1)+n)*(n+1))%A000203(n+1)`
-/

namespace A106315.P1849119815383405534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((1 - A049820 (n + 1) + (n : ℤ)) * (n + 1 : ℤ)) (A000203 (n + 1))

end

end A106315.P1849119815383405534

namespace A106315

/-- `((1-A049820(n+1)+n)*(n+1))%A000203(n+1)` -/
def P1849119815383405534.Spec : Prop :=
  ∀ n, P1849119815383405534.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P5531401040060325381

`(A168014(n+1)+n+1)%A000203(n+1)`
-/

namespace A106315.P5531401040060325381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168014 (n + 1) + (n + 1 : ℤ)) (A000203 (n + 1))

end

end A106315.P5531401040060325381

namespace A106315

/-- `(A168014(n+1)+n+1)%A000203(n+1)` -/
def P5531401040060325381.Spec : Prop :=
  ∀ n, P5531401040060325381.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P16441576688446043743

`A324051(A005940(n+2))`
-/

namespace A106315.P16441576688446043743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324051 (A005940 (n + 2)).toNat

end

end A106315.P16441576688446043743

namespace A106315

/-- `A324051(A005940(n+2))` -/
def P16441576688446043743.Spec : Prop :=
  ∀ n, P16441576688446043743.a n = A106315 (n + 1)

end A106315

/-! ## A106315.P6417438308466386050

`((n+1)*∏{e}[n+1, #+1])%∑{d}[n+1, #]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106315

/-- `((n+1)*∏{e}[n+1, #+1])%∑{d}[n+1, #]` -/
def P6417438308466386050.Spec : Prop :=
  ∀ n, (P6417438308466386050.a n : ℤ) = A106315 (n + 1)

theorem P6417438308466386050.correct : P6417438308466386050.Spec := by
  intro n
  simp only [A106315, Nat.add_sub_cancel]

end A106315

/-!
# A106316: Remainder of the harmonic residue of n when divided by n.

The programs for A106316, there is no canonical definition to state claims against.
-/

/-! ## A106316.P8962982013069206740

`(∑{d}[n+1, n+1+#]%∑{d}[n+1, #])%(n+1)`
-/

namespace A106316.P8962982013069206740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), (n + 1 + d)) % (∑ d ∈ Nat.divisors (f2 n), d) % (n + 1)

end

end A106316.P8962982013069206740

/-! ## A106316.P98303217731624419

`A106315(1+n)%(1+n)`
-/

namespace A106316.P98303217731624419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106315 (1 + n)) (1 + n : ℤ)

end

end A106316.P98303217731624419

/-! ## A106316.P12800950800138473887

`∑{d}[n+1, #]-A324047(n+1)`
-/

namespace A106316.P12800950800138473887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A324047 (n + 1)

end

end A106316.P12800950800138473887

/-! ## A106316.P13640538533713587732

`(A038040(n+1)%∑{d}[n+1, #])%(n+1)`
-/

namespace A106316.P13640538533713587732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A038040 (n + 1)) ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)) (n + 1 : ℤ)

end

end A106316.P13640538533713587732

/-! ## A106316.P4884803015983458113

`(∑{d}[n+1, lcm(#, n+1)]%A000203(n+1))%(n+1)`
-/

namespace A106316.P4884803015983458113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod ((∑ d ∈ Nat.divisors (f1 n), Nat.lcm d (n + 1) : ℕ) : ℤ) (A000203 (n + 1))) (n + 1 : ℤ)

end

end A106316.P4884803015983458113

/-! ## A106316.P13935560630223384875

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-A324045(n+1)`
-/

namespace A106316.P13935560630223384875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - (A324045 (n + 1) : ℚ)

end

end A106316.P13935560630223384875

/-! ## A106316.P13612775017474426132

`Δ[A002088(n)]-A324045(n+1)`
-/

namespace A106316.P13612775017474426132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A324045 (n + 1)

end

end A106316.P13612775017474426132

/-! ## A106316.P15514074520907425191

`Δ[A005728(n)]-A324045(n+1)`
-/

namespace A106316.P15514074520907425191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A324045 (n + 1)

end

end A106316.P15514074520907425191

/-! ## A106316.P8686831768313562548

`Δ[A160664(n)]-A324047(n+1)`
-/

namespace A106316.P8686831768313562548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A324047 (n + 1)

end

end A106316.P8686831768313562548

/-! ## A106316.P18265079163905630502

`A000010(n+1)-A324045(n+1)`
-/

namespace A106316.P18265079163905630502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - A324045 (n + 1)

end

end A106316.P18265079163905630502

/-!
# A106317: Numbers k such that the remainder of the harmonic residue of k when divided by k is k-1.

The programs for A106317, there is no canonical definition to state claims against.
-/

/-! ## A106317.P2733387144009458900

`eq[n, A106315(n+1)]+1`
-/

namespace A106317.P2733387144009458900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106315 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A106317.P2733387144009458900

/-! ## A106317.P5565469540157313520

`∪[21^n, A000040(n+1)]`
-/

namespace A106317.P5565469540157313520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  21 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A106317.P5565469540157313520

/-! ## A106317.P7985266743881025471

`∪[Δ[5^n+n], A015919(n+1)]`
-/

namespace A106317.P7985266743881025471
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A106317.P7985266743881025471

/-! ## A106317.P407880110215303223

`∪[Δ[5^n+n], A324050(n+1)]`
-/

namespace A106317.P407880110215303223
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A106317.P407880110215303223

/-! ## A106317.P16649651794682786198

`∪[27*a(n-1), Δ[A007504(n)]]` with `a(0)=1, a(1)=21`
-/

namespace A106317.P16649651794682786198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 21] fun n f1 =>
  27 * f1 (n - 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A106317.P16649651794682786198

/-!
# A106318: Bhaskara twins: n such that 2*n^2 = X^3 and 2*n^3 = Y^2.

The programs for A106318, the canonical program `A106318.P4247534376116463278` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106318 has offset 1).

The definition of A106318 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106318.P4247534376116463278

`2*(n+1)^6`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106318

/-- `2*(n+1)^6` -/
def P4247534376116463278.Spec : Prop :=
  ∀ n, (P4247534376116463278.a n : ℤ) = A106318 (n + 1)

theorem P4247534376116463278.correct : P4247534376116463278.Spec := by
  intro n
  simp only [A106318, Nat.add_sub_cancel]

end A106318

/-! ## A106318.P12924244526641449040

`ogf((2+114x+604x^2+604x^3+114x^4+2x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A106318.P12924244526641449040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 114, 604, 604, 114, 2] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A106318.P12924244526641449040

namespace A106318

/-- `ogf((2+114x+604x^2+604x^3+114x^4+2x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P12924244526641449040.Spec : Prop :=
  ∀ n, P12924244526641449040.a n = A106318 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12924244526641449040.correct : P12924244526641449040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106318, Nat.add_sub_cancel, A106318.P12924244526641449040.a, A106318.P4247534376116463278.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A106318

/-! ## A106318.P6927868649973186441

`∑[lcm(2, Δ[n^6])]`
-/

namespace A106318.P6927868649973186441
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106318.P6927868649973186441

namespace A106318

/-- `∑[lcm(2, Δ[n^6])]` -/
def P6927868649973186441.Spec : Prop :=
  ∀ n, (P6927868649973186441.a n : ℤ) = A106318 (n + 1)

end A106318

/-! ## A106318.P1080796191161113613

`record[2*(1-n)^6]`
-/

namespace A106318.P1080796191161113613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 - (n : ℤ)) ^ 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106318.P1080796191161113613

namespace A106318

/-- `record[2*(1-n)^6]` -/
def P1080796191161113613.Spec : Prop :=
  ∀ n, P1080796191161113613.a n = A106318 (n + 1)

end A106318

/-! ## A106318.P3591035538130777843

`floor(2/acot((n+1)^6))`
-/

namespace A106318.P3591035538130777843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot ((n + 1) ^ 6 : ℝ)⌋

end

end A106318.P3591035538130777843

namespace A106318

/-- `floor(2/acot((n+1)^6))` -/
def P3591035538130777843.Spec : Prop :=
  ∀ n, P3591035538130777843.a n = A106318 (n + 1)

end A106318

/-! ## A106318.P10027184765915239244

`2/tan(acot((n+1)^6))`
-/

namespace A106318.P10027184765915239244
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 / Real.tan (SequenceMachineLib.acot ((n + 1) ^ 6 : ℝ))

end

end A106318.P10027184765915239244

namespace A106318

/-- `2/tan(acot((n+1)^6))` -/
def P10027184765915239244.Spec : Prop :=
  ∀ n, P10027184765915239244.a n = (A106318 (n + 1) : ℝ)

end A106318

/-! ## A106318.P17863311571257375746

`(n+1)^6/cot(atan(2))`
-/

namespace A106318.P17863311571257375746
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 6 : ℝ) / Real.cot (Real.arctan (2 : ℝ))

end

end A106318.P17863311571257375746

namespace A106318

/-- `(n+1)^6/cot(atan(2))` -/
def P17863311571257375746.Spec : Prop :=
  ∀ n, P17863311571257375746.a n = (A106318 (n + 1) : ℝ)

end A106318

/-! ## A106318.P10672690688029833495

`2/record[(n-1)²]^-3`
-/

namespace A106318.P10672690688029833495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) ^ (-3 : ℤ)

end

end A106318.P10672690688029833495

namespace A106318

/-- `2/record[(n-1)²]^-3` -/
def P10672690688029833495.Spec : Prop :=
  ∀ n, P10672690688029833495.a n = (A106318 (n + 1) : ℚ)

end A106318

/-! ## A106318.P15534456588302058897

`((n+1)^3/cos(atan(1)))²`
-/

namespace A106318.P15534456588302058897
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 3 : ℝ) / Real.cos (Real.arctan (1 : ℝ))) ^ 2

end

end A106318.P15534456588302058897

namespace A106318

/-- `((n+1)^3/cos(atan(1)))²` -/
def P15534456588302058897.Spec : Prop :=
  ∀ n, P15534456588302058897.a n = (A106318 (n + 1) : ℝ)

end A106318

/-! ## A106318.P3187100131875249679

`((n+1)^3/sin(atan(1)))²`
-/

namespace A106318.P3187100131875249679
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 3 : ℝ) / Real.sin (Real.arctan (1 : ℝ))) ^ 2

end

end A106318.P3187100131875249679

namespace A106318

/-- `((n+1)^3/sin(atan(1)))²` -/
def P3187100131875249679.Spec : Prop :=
  ∀ n, P3187100131875249679.a n = (A106318 (n + 1) : ℝ)

end A106318

/-! ## A106318.P2474284915438394248

`((n+1)^3/cos(acot(1)))²`
-/

namespace A106318.P2474284915438394248
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 3 : ℝ) / Real.cos (SequenceMachineLib.acot (1 : ℝ))) ^ 2

end

end A106318.P2474284915438394248

namespace A106318

/-- `((n+1)^3/cos(acot(1)))²` -/
def P2474284915438394248.Spec : Prop :=
  ∀ n, P2474284915438394248.a n = (A106318 (n + 1) : ℝ)

end A106318

/-! ## A106318.P3912289819837341549

`((n+1)^3/sin(acot(1)))²`
-/

namespace A106318.P3912289819837341549
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 3 : ℝ) / Real.sin (SequenceMachineLib.acot (1 : ℝ))) ^ 2

end

end A106318.P3912289819837341549

namespace A106318

/-- `((n+1)^3/sin(acot(1)))²` -/
def P3912289819837341549.Spec : Prop :=
  ∀ n, P3912289819837341549.a n = (A106318 (n + 1) : ℝ)

end A106318

/-! ## A106318.P1969024129064102284

`∑[a(n-1)+4]^3/4` with `a(0)=2`
-/

namespace A106318.P1969024129064102284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 3 : ℕ) : ℚ) / 4

end

end A106318.P1969024129064102284

namespace A106318

/-- `∑[a(n-1)+4]^3/4` -/
def P1969024129064102284.Spec : Prop :=
  ∀ n, P1969024129064102284.a n = (A106318 (n + 1) : ℚ)

end A106318

/-! ## A106318.P9248966179793511161

`2/(n+1)^(gcd(n, n+1)-7)`
-/

namespace A106318.P9248966179793511161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) ^ ((Nat.gcd n (n + 1) : ℤ) - 7 : ℤ)

end

end A106318.P9248966179793511161

namespace A106318

/-- `2/(n+1)^(gcd(n, n+1)-7)` -/
def P9248966179793511161.Spec : Prop :=
  ∀ n, P9248966179793511161.a n = (A106318 (n + 1) : ℚ)

/-- Found by the tactic `unfold_simp`. -/
theorem P9248966179793511161.correct : P9248966179793511161.Spec := by
  intro n
  simp only [A106318, Nat.add_sub_cancel, A106318.P9248966179793511161.a, A106318.P4247534376116463278.a, SequenceMachineLib.memo_apply]
  try simp

end A106318

/-! ## A106318.P6870122679236090430

`a(n-1)/(n/(n+1))^6` with `a(0)=2`
-/

namespace A106318.P6870122679236090430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) / ((n : ℚ) / (n + 1 : ℚ)) ^ 6

end

end A106318.P6870122679236090430

namespace A106318

/-- `a(n-1)/(n/(n+1))^6` -/
def P6870122679236090430.Spec : Prop :=
  ∀ n, P6870122679236090430.a n = (A106318 (n + 1) : ℚ)

end A106318

/-! ## A106318.P3723842668245693332

`(n+1)²²*∑[a(n-1)+4]` with `a(0)=2`
-/

namespace A106318.P3723842668245693332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A106318.P3723842668245693332

namespace A106318

/-- `(n+1)²²*∑[a(n-1)+4]` -/
def P3723842668245693332.Spec : Prop :=
  ∀ n, (P3723842668245693332.a n : ℤ) = A106318 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3723842668245693332.correct : P3723842668245693332.Spec := by
  sequence_tactic Tactics.keepers_merged [A106318] [A106318.P3723842668245693332.f1, A106318.P3723842668245693332.a, A106318.P4247534376116463278.a] []

end A106318

/-! ## A106318.P13572863671705826265

`lcm(n+1, 2*((n+1)*(n+1)²)²)`
-/

namespace A106318.P13572863671705826265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (2 * ((n + 1) * (n + 1) ^ 2) ^ 2)

end

end A106318.P13572863671705826265

namespace A106318

/-- `lcm(n+1, 2*((n+1)*(n+1)²)²)` -/
def P13572863671705826265.Spec : Prop :=
  ∀ n, (P13572863671705826265.a n : ℤ) = A106318 (n + 1)

end A106318

/-! ## A106318.P17978470102679620369

`∑[2*A022522(n)]`
-/

namespace A106318.P17978470102679620369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106318.P17978470102679620369

namespace A106318

/-- `∑[2*A022522(n)]` -/
def P17978470102679620369.Spec : Prop :=
  ∀ n, P17978470102679620369.a n = A106318 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17978470102679620369.correct : P17978470102679620369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106318] [A106318.P17978470102679620369.f1, A106318.P17978470102679620369.a, A106318.P4247534376116463278.a] [A022522, A022522.P16854360949907572851.a]

end A106318

/-! ## A106318.P5565350919991218239

`A033431(n+1)²/2`
-/

namespace A106318.P5565350919991218239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033431 (n + 1) ^ 2 : ℚ) / 2

end

end A106318.P5565350919991218239

namespace A106318

/-- `A033431(n+1)²/2` -/
def P5565350919991218239.Spec : Prop :=
  ∀ n, P5565350919991218239.a n = (A106318 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5565350919991218239.correct : P5565350919991218239.Spec := by
  intro n
  simp only [A106318, Nat.add_sub_cancel, A106318.P5565350919991218239.a, A106318.P4247534376116463278.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A106318

/-! ## A106318.P6121533590862510087

`2*A123866(n+1)+2`
-/

namespace A106318.P6121533590862510087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123866 (n + 1) + 2

end

end A106318.P6121533590862510087

namespace A106318

/-- `2*A123866(n+1)+2` -/
def P6121533590862510087.Spec : Prop :=
  ∀ n, P6121533590862510087.a n = A106318 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6121533590862510087.correct : P6121533590862510087.Spec := by
  intro n
  simp only [A106318, Nat.add_sub_cancel, A106318.P6121533590862510087.a, A106318.P4247534376116463278.a, A123866, A123866.P11621378827014358143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A106318

/-!
# A106319: Values a of a Bhaskara pair (a,b), a<=b, sorted by value of b. A Bhaskara pair (a,b) is such that a^2 + b^2 = X^3 and a^3 + b^3 = Y^2.

The programs for A106319, there is no canonical definition to state claims against.
-/

/-! ## A106319.P748158038970654979

`A106320(n+1)/Δ[floor((n+1)*(3-sqrt(3)))]`
-/

namespace A106319.P748158038970654979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * (3 - Real.sqrt (3 : ℝ))⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106320 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A106319.P748158038970654979

/-! ## A106319.P11013247100982197193

`A355264(A257965(n+1))`
-/

namespace A106319.P11013247100982197193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355264 (A257965 (n + 1)).toNat

end

end A106319.P11013247100982197193

/-!
# A106320: Values b of a Bhaskara pair (a,b), a<=b, sorted on values of b. A Bhaskara pair (a,b) is such that a^2 + b^2 = X^3 and a^3 + b^3 = Y^2.

The programs for A106320, there is no canonical definition to state claims against.
-/

/-! ## A106320.P13749232051079789468

`A106319(n+1)*A177704(n+1)`
-/

namespace A106320.P13749232051079789468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106319 (n + 1) * A177704 (n + 1)

end

end A106320.P13749232051079789468

/-! ## A106320.P8129259649843849500

`gcd(2, A002531(n))*A106319(n+1)`
-/

namespace A106320.P8129259649843849500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A002531 n) : ℤ) * A106319 (n + 1)

end

end A106320.P8129259649843849500

/-! ## A106320.P13164002953011038660

`gcd(n, A168050(n))*A106319(n+1)`
-/

namespace A106320.P13164002953011038660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n : ℤ) (A168050 n) : ℤ) * A106319 (n + 1)

end

end A106320.P13164002953011038660

/-! ## A106320.P11310136982446589336

`A006519(A002531(n))*A106319(n+1)`
-/

namespace A106320.P11310136982446589336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A002531 n).toNat * A106319 (n + 1)

end

end A106320.P11310136982446589336

/-! ## A106320.P2152516445291186704

`A106319(n+1)*A154402(A079496(n))`
-/

namespace A106320.P2152516445291186704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106319 (n + 1) * A154402 (A079496 n).toNat

end

end A106320.P2152516445291186704

/-!
# A106323: Smaller of number pair whose squares are reversals of each other, with no leading zeros allowed.

The programs for A106323, there is no canonical definition to state claims against.
-/

/-! ## A106323.P10975832828590612785

`sqrt(A156316(n+1))`
-/

namespace A106323.P10975832828590612785
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A156316 (n + 1) : ℝ)

end

end A106323.P10975832828590612785

/-! ## A106323.P2771012514623381726

`root(A156316(1+n), 2)`
-/

namespace A106323.P2771012514623381726
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A156316 (1 + n) : ℝ) ^ (1 / (2 : ℝ))

end

end A106323.P2771012514623381726

/-! ## A106323.P13314296017323676843

`∩[A035123(n+1), A112055(n+1)]`
-/

namespace A106323.P13314296017323676843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106323.P13314296017323676843

/-! ## A106323.P12821270143841717656

`∩[A035123(n+1), A233998(n+1)]`
-/

namespace A106323.P12821270143841717656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233998 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106323.P12821270143841717656

/-!
# A106325: Smallest semiprime not less than n.

The programs for A106325, there is no canonical definition to state claims against.
-/

/-! ## A106325.P13668890016625521237

`fp[A179312(n+1)]+1`
-/

namespace A106325.P13668890016625521237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A106325.P13668890016625521237

/-! ## A106325.P13460181837307267807

`fp[A210615(n+1)]+1`
-/

namespace A106325.P13460181837307267807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210615 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A106325.P13460181837307267807

/-! ## A106325.P14616200361367235688

`A001358(∑[char[A179312(1+n)]])`
-/

namespace A106325.P14616200361367235688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179312 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A106325.P14616200361367235688

/-! ## A106325.P12297716393185956622

`A176540(∑[char[A176540(n+2)]]+2)`
-/

namespace A106325.P12297716393185956622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A106325.P12297716393185956622

/-! ## A106325.P11658974065422089999

`A186621(∑[char[A087112(n+1)]]+1)+1`
-/

namespace A106325.P11658974065422089999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 1

end

end A106325.P11658974065422089999

/-! ## A106325.P11445055044585796032

`A186621(∑[char[A186621(n+1)+1]]+1)+1`
-/

namespace A106325.P11445055044585796032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 1

end

end A106325.P11445055044585796032

/-!
# A106326: Smallest odd semiprime not less than n.

The programs for A106326, the canonical program `A106326.P9647623559185088738` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106326 has offset 1).

The definition of A106326 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106326.P9647623559185088738

`A046315(∑[char[A046315(1+n)]]+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A106326

/-- `A046315(∑[char[A046315(1+n)]]+1)` -/
def P9647623559185088738.Spec : Prop :=
  ∀ n, P9647623559185088738.a n = A106326 (n + 1)

theorem P9647623559185088738.correct : P9647623559185088738.Spec := by
  intro n
  simp only [A106326, Nat.add_sub_cancel]

end A106326

/-!
# A106327: Row sums of triangle in A106243 (or A106242).

The programs for A106327, there is no canonical definition to state claims against.
-/

/-! ## A106327.P10085965138624504717

`A059294(n)+Δ[A059294(n)/2]`
-/

namespace A106327.P10085965138624504717
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059294 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059294 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A106327.P10085965138624504717

/-! ## A106327.P12684898782833500539

`(A059294(n+1)+A059294(n))/2`
-/

namespace A106327.P12684898782833500539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059294 (n + 1) + A059294 n : ℚ) / 2

end

end A106327.P12684898782833500539

/-! ## A106327.P5638547560975262009

`A094331(A001586(n)+A000045(n))`
-/

namespace A106327.P5638547560975262009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094331 (A001586 n + A000045 n).toNat

end

end A106327.P5638547560975262009

/-!
# A106328: Numbers j such that 8*(j^2) + 9 = k^2 for some positive number k.

The programs for A106328, the canonical program `A106328.P17340888807387618505` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106328 has offset 1).

The definition of A106328 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106328.P8945768366029090027

`ogf(3x/(1-6x+x^2))`
-/

namespace A106328.P8945768366029090027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -6, 1] n

end

end A106328.P8945768366029090027

namespace A106328

/-- `ogf(3x/(1-6x+x^2))` -/
def P8945768366029090027.Spec : Prop :=
  ∀ n, P8945768366029090027.a n = A106328 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8945768366029090027.correct : P8945768366029090027.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106328, Nat.add_sub_cancel, A106328.P8945768366029090027.a, A106328.P17340888807387618505.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A106328

/-! ## A106328.P17340888807387618505

`6*a(n-1)-a(n-2)` with `a(0)=0, a(1)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106328

/-- `6*a(n-1)-a(n-2)` -/
def P17340888807387618505.Spec : Prop :=
  ∀ n, P17340888807387618505.a n = A106328 (n + 1)

theorem P17340888807387618505.correct : P17340888807387618505.Spec := by
  intro n
  simp only [A106328, Nat.add_sub_cancel]

end A106328

/-! ## A106328.P4151115086582010803

`3*A001109(n)`
-/

namespace A106328.P4151115086582010803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001109 n

end

end A106328.P4151115086582010803

namespace A106328

/-- `3*A001109(n)` -/
def P4151115086582010803.Spec : Prop :=
  ∀ n, P4151115086582010803.a n = A106328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4151115086582010803.correct : P4151115086582010803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P4151115086582010803.a, A106328.P17340888807387618505.a] [A001109, A001109.P14455961844001046772.a]

end A106328

/-! ## A106328.P9898497835875976205

`3/4*A005319(n)`
-/

namespace A106328.P9898497835875976205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 4 * (A005319 n : ℚ)

end

end A106328.P9898497835875976205

namespace A106328

/-- `3/4*A005319(n)` -/
def P9898497835875976205.Spec : Prop :=
  ∀ n, P9898497835875976205.a n = (A106328 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9898497835875976205.correct : P9898497835875976205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P9898497835875976205.a, A106328.P17340888807387618505.a] [A005319, A005319.P15449255435461724459.a]

end A106328

/-! ## A106328.P2804168711511826075

`3*∑{#}[n, C(2*n, 2*#+1)*2^(#-1)]`
-/

namespace A106328.P2804168711511826075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (2 * n) (2 * k + 1) : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1 : ℤ))

end

end A106328.P2804168711511826075

namespace A106328

/-- `3*∑{#}[n, C(2*n, 2*#+1)*2^(#-1)]` -/
def P2804168711511826075.Spec : Prop :=
  ∀ n, P2804168711511826075.a n = (A106328 (n + 1) : ℚ)

end A106328

/-! ## A106328.P15650689868983713860

`A075848(n)/2`
-/

namespace A106328.P15650689868983713860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075848 n : ℚ) / 2

end

end A106328.P15650689868983713860

namespace A106328

/-- `A075848(n)/2` -/
def P15650689868983713860.Spec : Prop :=
  ∀ n, P15650689868983713860.a n = (A106328 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15650689868983713860.correct : P15650689868983713860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P15650689868983713860.a, A106328.P17340888807387618505.a] [A075848, A075848.P12689518413340884517.a]

end A106328

/-! ## A106328.P10372598638767278158

`record[-A108931(n)]`
-/

namespace A106328.P10372598638767278158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A108931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106328.P10372598638767278158

namespace A106328

/-- `record[-A108931(n)]` -/
def P10372598638767278158.Spec : Prop :=
  ∀ n, P10372598638767278158.a n = A106328 (n + 1)

end A106328

/-! ## A106328.P9161399098346960744

`abs(A108931(2*n))`
-/

namespace A106328.P9161399098346960744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108931 (2 * n)|

end

end A106328.P9161399098346960744

namespace A106328

/-- `abs(A108931(2*n))` -/
def P9161399098346960744.Spec : Prop :=
  ∀ n, P9161399098346960744.a n = A106328 (n + 1)

end A106328

/-! ## A106328.P16711996758263746147

`A301318(3*n+1)`
-/

namespace A106328.P16711996758263746147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301318 (3 * n + 1)

end

end A106328.P16711996758263746147

namespace A106328

/-- `A301318(3*n+1)` -/
def P16711996758263746147.Spec : Prop :=
  ∀ n, P16711996758263746147.a n = A106328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16711996758263746147.correct : P16711996758263746147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P16711996758263746147.a, A106328.P17340888807387618505.a] [A301318, A301318.P2478555991815130875.a]

end A106328

/-! ## A106328.P9733100020222140865

`A276602(n+1)/3`
-/

namespace A106328.P9733100020222140865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276602 (n + 1) : ℚ) / 3

end

end A106328.P9733100020222140865

namespace A106328

/-- `A276602(n+1)/3` -/
def P9733100020222140865.Spec : Prop :=
  ∀ n, P9733100020222140865.a n = (A106328 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9733100020222140865.correct : P9733100020222140865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P9733100020222140865.a, A106328.P17340888807387618505.a] [A276602, A276602.P13964139942716156229.a]

end A106328

/-! ## A106328.P2418611251020906230

`3/2*A001542(n)`
-/

namespace A106328.P2418611251020906230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A001542 n : ℚ)

end

end A106328.P2418611251020906230

namespace A106328

/-- `3/2*A001542(n)` -/
def P2418611251020906230.Spec : Prop :=
  ∀ n, P2418611251020906230.a n = (A106328 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2418611251020906230.correct : P2418611251020906230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P2418611251020906230.a, A106328.P17340888807387618505.a] [A001542, A001542.P12377176778292333708.a]

end A106328

/-! ## A106328.P3474711916624543114

`3/8*A081554(n)`
-/

namespace A106328.P3474711916624543114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 8 * (A081554 n : ℚ)

end

end A106328.P3474711916624543114

namespace A106328

/-- `3/8*A081554(n)` -/
def P3474711916624543114.Spec : Prop :=
  ∀ n, P3474711916624543114.a n = (A106328 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3474711916624543114.correct : P3474711916624543114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P3474711916624543114.a, A106328.P17340888807387618505.a] [A081554, A081554.P7660695786809032518.a]

end A106328

/-! ## A106328.P7238296320788664072

`3*floor(A182189(n)/2)`
-/

namespace A106328.P7238296320788664072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ⌊(A182189 n : ℚ) / 2⌋

end

end A106328.P7238296320788664072

namespace A106328

/-- `3*floor(A182189(n)/2)` -/
def P7238296320788664072.Spec : Prop :=
  ∀ n, P7238296320788664072.a n = A106328 (n + 1)

end A106328

/-! ## A106328.P465952210044097068

`3*A204512(2*(n+1))`
-/

namespace A106328.P465952210044097068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A204512 (2 * (n + 1))

end

end A106328.P465952210044097068

namespace A106328

/-- `3*A204512(2*(n+1))` -/
def P465952210044097068.Spec : Prop :=
  ∀ n, P465952210044097068.a n = A106328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P465952210044097068.correct : P465952210044097068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P465952210044097068.a, A106328.P17340888807387618505.a] [A204512, A204512.P17278535945258633689.a]

end A106328

/-! ## A106328.P17674053568335951862

`3*A000129(2*n)/2`
-/

namespace A106328.P17674053568335951862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A000129 (2 * n) : ℚ) / 2)

end

end A106328.P17674053568335951862

namespace A106328

/-- `3*A000129(2*n)/2` -/
def P17674053568335951862.Spec : Prop :=
  ∀ n, P17674053568335951862.a n = (A106328 (n + 1) : ℚ)

end A106328

/-! ## A106328.P13187571593232092985

`3/5*A276598(n+1)`
-/

namespace A106328.P13187571593232092985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 5 * (A276598 (n + 1) : ℚ)

end

end A106328.P13187571593232092985

namespace A106328

/-- `3/5*A276598(n+1)` -/
def P13187571593232092985.Spec : Prop :=
  ∀ n, P13187571593232092985.a n = (A106328 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13187571593232092985.correct : P13187571593232092985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P13187571593232092985.a, A106328.P17340888807387618505.a] [A276598, A276598.P9748517533787666142.a]

end A106328

/-! ## A106328.P16235835003547994240

`3*A105635(A004273(n))`
-/

namespace A106328.P16235835003547994240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A105635 (A004273 n).toNat

end

end A106328.P16235835003547994240

namespace A106328

/-- `3*A105635(A004273(n))` -/
def P16235835003547994240.Spec : Prop :=
  ∀ n, P16235835003547994240.a n = A106328 (n + 1)

end A106328

/-! ## A106328.P4254137879274210383

`A001542(n)+A001109(n)`
-/

namespace A106328.P4254137879274210383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 n + A001109 n

end

end A106328.P4254137879274210383

namespace A106328

/-- `A001542(n)+A001109(n)` -/
def P4254137879274210383.Spec : Prop :=
  ∀ n, P4254137879274210383.a n = A106328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4254137879274210383.correct : P4254137879274210383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P4254137879274210383.a, A106328.P17340888807387618505.a] [A001109, A001109.P14455961844001046772.a, A001542, A001542.P12377176778292333708.a]

end A106328

/-! ## A106328.P12197425494374615621

`A182435(n)+A053141(n)`
-/

namespace A106328.P12197425494374615621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182435 n + A053141 n

end

end A106328.P12197425494374615621

namespace A106328

/-- `A182435(n)+A053141(n)` -/
def P12197425494374615621.Spec : Prop :=
  ∀ n, P12197425494374615621.a n = A106328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12197425494374615621.correct : P12197425494374615621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P12197425494374615621.a, A106328.P17340888807387618505.a] [A053141, A053141.P8046980471257932056.a, A182435, A182435.P17348302907344370827.a]

end A106328

/-! ## A106328.P1530217081569994152

`A005319(n)-A001109(n)`
-/

namespace A106328.P1530217081569994152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005319 n - A001109 n

end

end A106328.P1530217081569994152

namespace A106328

/-- `A005319(n)-A001109(n)` -/
def P1530217081569994152.Spec : Prop :=
  ∀ n, P1530217081569994152.a n = A106328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1530217081569994152.correct : P1530217081569994152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106328] [A106328.P1530217081569994152.a, A106328.P17340888807387618505.a] [A001109, A001109.P14455961844001046772.a, A005319, A005319.P15449255435461724459.a]

end A106328

/-!
# A106329: Numbers k such that k^2 = 8*j^2 + 9.

The programs for A106329, the canonical program `A106329.P8528803051904196951` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106329 has offset 1).

The definition of A106329 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106329.P11347840290899120817

`ogf((3-9x)/(1-6x+x^2))`
-/

namespace A106329.P11347840290899120817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9] [1, -6, 1] n

end

end A106329.P11347840290899120817

namespace A106329

/-- `ogf((3-9x)/(1-6x+x^2))` -/
def P11347840290899120817.Spec : Prop :=
  ∀ n, P11347840290899120817.a n = A106329 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11347840290899120817.correct : P11347840290899120817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106329, Nat.add_sub_cancel, A106329.P11347840290899120817.a, A106329.P8528803051904196951.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A106329

/-! ## A106329.P8528803051904196951

`6*a(n-1)-a(n-2)` with `a(0)=3, a(1)=9`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106329

/-- `6*a(n-1)-a(n-2)` -/
def P8528803051904196951.Spec : Prop :=
  ∀ n, P8528803051904196951.a n = A106329 (n + 1)

theorem P8528803051904196951.correct : P8528803051904196951.Spec := by
  intro n
  simp only [A106329, Nat.add_sub_cancel]

end A106329

/-! ## A106329.P15413048017404445509

`3/2*A003499(n)`
-/

namespace A106329.P15413048017404445509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A003499 n : ℚ)

end

end A106329.P15413048017404445509

namespace A106329

/-- `3/2*A003499(n)` -/
def P15413048017404445509.Spec : Prop :=
  ∀ n, P15413048017404445509.a n = (A106329 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15413048017404445509.correct : P15413048017404445509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P15413048017404445509.a, A106329.P8528803051904196951.a] [A003499, A003499.P14975825228902094244.a]

end A106329

/-! ## A106329.P16744853560083386196

`3*∑{#}[n, C(2*n, 2*#)*2^#]`
-/

namespace A106329.P16744853560083386196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n) (2 * k) * 2 ^ k)

end

end A106329.P16744853560083386196

namespace A106329

/-- `3*∑{#}[n, C(2*n, 2*#)*2^#]` -/
def P16744853560083386196.Spec : Prop :=
  ∀ n, (P16744853560083386196.a n : ℤ) = A106329 (n + 1)

end A106329

/-! ## A106329.P12826515494680390128

`record[a(n-2)-(a(n-1)+a(n-1))]` with `a(0)=3, a(1)=3`
-/

namespace A106329.P12826515494680390128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106329.P12826515494680390128

namespace A106329

/-- `record[a(n-2)-(a(n-1)+a(n-1))]` -/
def P12826515494680390128.Spec : Prop :=
  ∀ n, P12826515494680390128.a n = A106329 (n + 1)

end A106329

/-! ## A106329.P16090524809894063001

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=3, a(1)=3`
-/

namespace A106329.P16090524809894063001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106329.P16090524809894063001

namespace A106329

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P16090524809894063001.Spec : Prop :=
  ∀ n, P16090524809894063001.a n = A106329 (n + 1)

end A106329

/-! ## A106329.P18367506784846305532

`3*A001541(n)`
-/

namespace A106329.P18367506784846305532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001541 n

end

end A106329.P18367506784846305532

namespace A106329

/-- `3*A001541(n)` -/
def P18367506784846305532.Spec : Prop :=
  ∀ n, P18367506784846305532.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18367506784846305532.correct : P18367506784846305532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P18367506784846305532.a, A106329.P8528803051904196951.a] [A001541, A001541.P3730671586373433410.a]

end A106329

/-! ## A106329.P1909327282970951045

`Δ[3*A182435(n)]`
-/

namespace A106329.P1909327282970951045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A182435 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106329.P1909327282970951045

namespace A106329

/-- `Δ[3*A182435(n)]` -/
def P1909327282970951045.Spec : Prop :=
  ∀ n, P1909327282970951045.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1909327282970951045.correct : P1909327282970951045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P1909327282970951045.f1, A106329.P1909327282970951045.a, A106329.P8528803051904196951.a] [A182435, A182435.P17348302907344370827.a]

end A106329

/-! ## A106329.P12313282034363191265

`record[3*A123335(n)]`
-/

namespace A106329.P12313282034363191265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A123335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106329.P12313282034363191265

namespace A106329

/-- `record[3*A123335(n)]` -/
def P12313282034363191265.Spec : Prop :=
  ∀ n, P12313282034363191265.a n = A106329 (n + 1)

end A106329

/-! ## A106329.P465827136732689930

`2*A072221(n)+1`
-/

namespace A106329.P465827136732689930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072221 n + 1

end

end A106329.P465827136732689930

namespace A106329

/-- `2*A072221(n)+1` -/
def P465827136732689930.Spec : Prop :=
  ∀ n, P465827136732689930.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P465827136732689930.correct : P465827136732689930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P465827136732689930.a, A106329.P8528803051904196951.a] [A072221, A072221.P2930931014994446438.a]

end A106329

/-! ## A106329.P18408013572415351086

`2*A270889(n)-3`
-/

namespace A106329.P18408013572415351086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A270889 n - 3

end

end A106329.P18408013572415351086

namespace A106329

/-- `2*A270889(n)-3` -/
def P18408013572415351086.Spec : Prop :=
  ∀ n, P18408013572415351086.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18408013572415351086.correct : P18408013572415351086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P18408013572415351086.a, A106329.P8528803051904196951.a] [A270889, A270889.P5588106501415036233.a]

end A106329

/-! ## A106329.P17516654637716862534

`3*A001333(2*n)`
-/

namespace A106329.P17516654637716862534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001333 (2 * n)

end

end A106329.P17516654637716862534

namespace A106329

/-- `3*A001333(2*n)` -/
def P17516654637716862534.Spec : Prop :=
  ∀ n, P17516654637716862534.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17516654637716862534.correct : P17516654637716862534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P17516654637716862534.a, A106329.P8528803051904196951.a] [A001333, A001333.P7655660048620087713.a]

end A106329

/-! ## A106329.P8818160106184751404

`3*A079496(2*n)`
-/

namespace A106329.P8818160106184751404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A079496 (2 * n)

end

end A106329.P8818160106184751404

namespace A106329

/-- `3*A079496(2*n)` -/
def P8818160106184751404.Spec : Prop :=
  ∀ n, P8818160106184751404.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8818160106184751404.correct : P8818160106184751404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P8818160106184751404.a, A106329.P8528803051904196951.a] [A079496, A079496.P13642259077477733113.a]

end A106329

/-! ## A106329.P13690740772070241898

`3*A123335(2*n)`
-/

namespace A106329.P13690740772070241898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A123335 (2 * n)

end

end A106329.P13690740772070241898

namespace A106329

/-- `3*A123335(2*n)` -/
def P13690740772070241898.Spec : Prop :=
  ∀ n, P13690740772070241898.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13690740772070241898.correct : P13690740772070241898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P13690740772070241898.a, A106329.P8528803051904196951.a] [A123335, A123335.P5525109471307577526.a]

end A106329

/-! ## A106329.P15846660909398046710

`3*A126354(Δ[n²])`
-/

namespace A106329.P15846660909398046710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A126354 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A106329.P15846660909398046710

namespace A106329

/-- `3*A126354(Δ[n²])` -/
def P15846660909398046710.Spec : Prop :=
  ∀ n, P15846660909398046710.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15846660909398046710.correct : P15846660909398046710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P15846660909398046710.f1, A106329.P15846660909398046710.a, A106329.P8528803051904196951.a] [A126354, A126354.P1283488276151876874.a]

end A106329

/-! ## A106329.P17995581615679068999

`3*(A082639(n+1)+1)`
-/

namespace A106329.P17995581615679068999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A082639 (n + 1) + 1)

end

end A106329.P17995581615679068999

namespace A106329

/-- `3*(A082639(n+1)+1)` -/
def P17995581615679068999.Spec : Prop :=
  ∀ n, P17995581615679068999.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17995581615679068999.correct : P17995581615679068999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P17995581615679068999.a, A106329.P8528803051904196951.a] [A082639, A082639.P935877402528510727.a]

end A106329

/-! ## A106329.P5810112462815717112

`3*(A099938(n+1)-1)`
-/

namespace A106329.P5810112462815717112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A099938 (n + 1) - 1)

end

end A106329.P5810112462815717112

namespace A106329

/-- `3*(A099938(n+1)-1)` -/
def P5810112462815717112.Spec : Prop :=
  ∀ n, P5810112462815717112.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5810112462815717112.correct : P5810112462815717112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P5810112462815717112.a, A106329.P8528803051904196951.a] [A099938, A099938.P1452447152184168499.a]

end A106329

/-! ## A106329.P8657149535269896931

`3*A204514(2*(n+1))`
-/

namespace A106329.P8657149535269896931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A204514 (2 * (n + 1))

end

end A106329.P8657149535269896931

namespace A106329

/-- `3*A204514(2*(n+1))` -/
def P8657149535269896931.Spec : Prop :=
  ∀ n, P8657149535269896931.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8657149535269896931.correct : P8657149535269896931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P8657149535269896931.a, A106329.P8528803051904196951.a] [A204514, A204514.P14950219136531246543.a]

end A106329

/-! ## A106329.P14217441545482246021

`2*A033539(2*n+1)+1`
-/

namespace A106329.P14217441545482246021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033539 (2 * n + 1) + 1

end

end A106329.P14217441545482246021

namespace A106329

/-- `2*A033539(2*n+1)+1` -/
def P14217441545482246021.Spec : Prop :=
  ∀ n, P14217441545482246021.a n = A106329 (n + 1)

end A106329

/-! ## A106329.P7779021628734222199

`A003499(n)+A001541(n)`
-/

namespace A106329.P7779021628734222199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003499 n + A001541 n

end

end A106329.P7779021628734222199

namespace A106329

/-- `A003499(n)+A001541(n)` -/
def P7779021628734222199.Spec : Prop :=
  ∀ n, P7779021628734222199.a n = A106329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7779021628734222199.correct : P7779021628734222199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106329] [A106329.P7779021628734222199.a, A106329.P8528803051904196951.a] [A001541, A001541.P3730671586373433410.a, A003499, A003499.P14975825228902094244.a]

end A106329

/-!
# A106330: Numbers k such that k^2 = 24*j^2 + 25.

The programs for A106330, the canonical program `A106330.P2080270228110356203` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106330 has offset 1).

The definition of A106330 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106330.P2080270228110356203

`ogf((5+7x+11x^2-25x^3-11x^4-7x^5)/(1-10x^3+x^6))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106330

/-- `ogf((5+7x+11x^2-25x^3-11x^4-7x^5)/(1-10x^3+x^6))` -/
def P2080270228110356203.Spec : Prop :=
  ∀ n, P2080270228110356203.a n = A106330 (n + 1)

theorem P2080270228110356203.correct : P2080270228110356203.Spec := by
  intro n
  simp only [A106330, Nat.add_sub_cancel]

end A106330

/-! ## A106330.P1254037751441131595

`1+2*A233231(n)`
-/

namespace A106330.P1254037751441131595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A233231 n

end

end A106330.P1254037751441131595

namespace A106330

/-- `1+2*A233231(n)` -/
def P1254037751441131595.Spec : Prop :=
  ∀ n, P1254037751441131595.a n = A106330 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1254037751441131595.correct : P1254037751441131595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106330] [A106330.P1254037751441131595.a, A106330.P2080270228110356203.a] [A233231, A233231.P12501250414486615956.a]

end A106330

/-! ## A106330.P4664263220524431385

`A130773(A233231(n))`
-/

namespace A106330.P4664263220524431385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (A233231 n).toNat

end

end A106330.P4664263220524431385

namespace A106330

/-- `A130773(A233231(n))` -/
def P4664263220524431385.Spec : Prop :=
  ∀ n, P4664263220524431385.a n = A106330 (n + 1)

end A106330

/-!
# A106331: Numbers j such that 24*(j^2) + 25 = k^2.

The programs for A106331, the canonical program `A106331.P11358673231058897121` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106331 has offset 1).

The definition of A106331 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106331.P11358673231058897121

`10*a(n-3)-a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=5, a(4)=12, a(5)=21`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106331

/-- `10*a(n-3)-a(n-6)` -/
def P11358673231058897121.Spec : Prop :=
  ∀ n, P11358673231058897121.a n = A106331 (n + 1)

theorem P11358673231058897121.correct : P11358673231058897121.Spec := by
  intro n
  simp only [A106331, Nat.add_sub_cancel]

end A106331

/-! ## A106331.P11458252360502631879

`ogf((x+2x^2+5x^3+2x^4+x^5)/(1-10x^3+x^6))`
-/

namespace A106331.P11458252360502631879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 5, 2, 1] [1, 0, 0, -10, 0, 0, 1] n

end

end A106331.P11458252360502631879

namespace A106331

/-- `ogf((x+2x^2+5x^3+2x^4+x^5)/(1-10x^3+x^6))` -/
def P11458252360502631879.Spec : Prop :=
  ∀ n, P11458252360502631879.a n = A106331 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11458252360502631879.correct : P11458252360502631879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106331, Nat.add_sub_cancel, A106331.P11458252360502631879.a, A106331.P11358673231058897121.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A106331

/-! ## A106331.P9520270326392015342

`∪[A077410(n), Δ[A080873(n)]]`
-/

namespace A106331.P9520270326392015342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A106331.P9520270326392015342

namespace A106331

/-- `∪[A077410(n), Δ[A080873(n)]]` -/
def P9520270326392015342.Spec : Prop :=
  ∀ n, (P9520270326392015342.a n : ℤ) = A106331 (n + 1)

end A106331

/-! ## A106331.P14714505222729826754

`∪[A077410(n), Δ[A080874(n)]]`
-/

namespace A106331.P14714505222729826754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080874 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A106331.P14714505222729826754

namespace A106331

/-- `∪[A077410(n), Δ[A080874(n)]]` -/
def P14714505222729826754.Spec : Prop :=
  ∀ n, (P14714505222729826754.a n : ℤ) = A106331 (n + 1)

end A106331

/-! ## A106331.P10629096950534241306

`(A004189(n)*A106330(2*n+1))%A001079(n)`
-/

namespace A106331.P10629096950534241306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004189 n * A106330 (2 * n + 1)) (A001079 n)

end

end A106331.P10629096950534241306

namespace A106331

/-- `(A004189(n)*A106330(2*n+1))%A001079(n)` -/
def P10629096950534241306.Spec : Prop :=
  ∀ n, P10629096950534241306.a n = A106331 (n + 1)

end A106331

/-!
# A106336: Number of ways of writing n as the sum of n+1 triangular numbers, divided by n+1.

The programs for A106336, there is no canonical definition to state claims against.
-/

/-! ## A106336.P14500525795047567708

`A286180(A056220(n+1))/(n+1)`
-/

namespace A106336.P14500525795047567708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286180 (A056220 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A106336.P14500525795047567708

/-! ## A106336.P10405417139439100710

`A286180(A001844(n)+2*n)/(n+1)`
-/

namespace A106336.P10405417139439100710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286180 (A001844 n + (2 * n : ℤ)).toNat : ℚ) / (n + 1 : ℚ)

end

end A106336.P10405417139439100710

/-! ## A106336.P14256161360090926615

`A286180(A001844(n)+n+n)/(n+1)`
-/

namespace A106336.P14256161360090926615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286180 (A001844 n + (n : ℤ) + (n : ℤ)).toNat : ℚ) / (n + 1 : ℚ)

end

end A106336.P14256161360090926615

/-! ## A106336.P11001539305892480850

`A286180(A000217(Δ[n²])+n)/(n+1)`
-/

namespace A106336.P11001539305892480850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286180 (A000217 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (n : ℤ)).toNat : ℚ) / (n + 1 : ℚ)

end

end A106336.P11001539305892480850

/-! ## A106336.P1720517717567008226

`A226974(A004881(n+1))`
-/

namespace A106336.P1720517717567008226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226974 (A004881 (n + 1)).toNat

end

end A106336.P1720517717567008226

/-!
# A106337: Number of ways of writing n as the sum of n triangular numbers.

The programs for A106337, there is no canonical definition to state claims against.
-/

/-! ## A106337.P1286922408072240617

`A286180(∑[4*n])`
-/

namespace A106337.P1286922408072240617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286180 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A106337.P1286922408072240617

/-!
# A106339: Absolute row sums of triangle A106338.

The programs for A106339, there is no canonical definition to state claims against.
-/

/-! ## A106339.P13257070120643793338

`A006093(∑[A305533(n)])`
-/

namespace A106339.P13257070120643793338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305533 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A106339.P13257070120643793338

/-! ## A106339.P13113037551225067003

`∑[∏[A117137(A000932(n))]]`
-/

namespace A106339.P13113037551225067003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117137 (A000932 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106339.P13113037551225067003

/-!
# A106341: Column 1 of triangle A106340.

The programs for A106341, there is no canonical definition to state claims against.
-/

/-! ## A106341.P6345867234906507695

`A106340(∑[n+1]+1)`
-/

namespace A106341.P6345867234906507695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106340 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A106341.P6345867234906507695

/-!
# A106343: Column 0 of triangle A106342, which is the matrix inverse of the triangle A008278 of Stirling numbers of 2nd kind.

The programs for A106343, there is no canonical definition to state claims against.
-/

/-! ## A106343.P12446141074851733861

`A106342(∑[n])`
-/

namespace A106343.P12446141074851733861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106342 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A106343.P12446141074851733861

/-!
# A106344: Triangle read by rows: T(n,k) = binomial(k,n-k) mod 2.

The programs for A106344, the canonical program `A106344.P11695765319204098342` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106344 has offset 0).

The definition of A106344 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(col(n), row(n)-col(n))%2` (program `A106344.P11695765319204098342`, by `A106344.P11695765319204098342.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A106344.P11695765319204098342

`C(col(n), row(n)-col(n))%2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106344

/-- `C(col(n), row(n)-col(n))%2` -/
def P11695765319204098342.Spec : Prop :=
  ∀ n, (P11695765319204098342.a n : ℤ) = A106344 n

theorem P11695765319204098342.correct : P11695765319204098342.Spec := by
  intro n
  simp only [A106344]

end A106344

/-! ## A106344.P1123561649351654777

`xor(T(n-1,k-1), T(n-2,k-1))` with `a(0)=1`
-/

namespace A106344.P1123561649351654777
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2Left a n)

end

end A106344.P1123561649351654777

namespace A106344

/-- `xor(T(n-1,k-1), T(n-2,k-1))` -/
def P1123561649351654777.Spec : Prop :=
  ∀ n, (P1123561649351654777.a n : ℤ) = A106344 n

end A106344

/-! ## A106344.P16431718201004954586

`abs(T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A106344.P16431718201004954586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n|

end

end A106344.P16431718201004954586

namespace A106344

/-- `abs(T(n-1,k-1)-T(n-2,k-1))` -/
def P16431718201004954586.Spec : Prop :=
  ∀ n, P16431718201004954586.a n = A106344 n

end A106344

/-! ## A106344.P17746921741480477023

`(T(n-1,k-1)-T(n-2,k-1))²` with `a(0)=1`
-/

namespace A106344.P17746921741480477023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n) ^ 2

end

end A106344.P17746921741480477023

namespace A106344

/-- `(T(n-1,k-1)-T(n-2,k-1))²` -/
def P17746921741480477023.Spec : Prop :=
  ∀ n, P17746921741480477023.a n = A106344 n

end A106344

/-! ## A106344.P5722649103654901957

`dr(T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A106344.P5722649103654901957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.digitalRoot (((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) - ((SequenceMachineLib.triUp2Left a n : ℕ) : ℤ))

end

end A106344.P5722649103654901957

namespace A106344

/-- `dr(T(n-1,k-1)-T(n-2,k-1))` -/
def P5722649103654901957.Spec : Prop :=
  ∀ n, (P5722649103654901957.a n : ℤ) = A106344 n

end A106344

/-! ## A106344.P8305689783651521770

`(T(n-1,k-1)-T(n-2,k-1))^4` with `a(0)=1`
-/

namespace A106344.P8305689783651521770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n) ^ 4

end

end A106344.P8305689783651521770

namespace A106344

/-- `(T(n-1,k-1)-T(n-2,k-1))^4` -/
def P8305689783651521770.Spec : Prop :=
  ∀ n, P8305689783651521770.a n = A106344 n

end A106344

/-! ## A106344.P2277691263362943677

`(T(n-1,k-1)+T(n-2,k-1))%2` with `a(0)=1`
-/

namespace A106344.P2277691263362943677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n) % 2

end

end A106344.P2277691263362943677

namespace A106344

/-- `(T(n-1,k-1)+T(n-2,k-1))%2` -/
def P2277691263362943677.Spec : Prop :=
  ∀ n, (P2277691263362943677.a n : ℤ) = A106344 n

end A106344

/-! ## A106344.P5082209718159269326

`and(1, T(n-2,k-1)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A106344.P5082209718159269326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land 1 (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n)

end

end A106344.P5082209718159269326

namespace A106344

/-- `and(1, T(n-2,k-1)+T(n-1,k-1))` -/
def P5082209718159269326.Spec : Prop :=
  ∀ n, (P5082209718159269326.a n : ℤ) = A106344 n

end A106344

/-! ## A106344.P5995133992214366839

`and(1, T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A106344.P5995133992214366839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A106344.P5995133992214366839

namespace A106344

/-- `and(1, T(n-1,k-1)-T(n-2,k-1))` -/
def P5995133992214366839.Spec : Prop :=
  ∀ n, P5995133992214366839.a n = A106344 n

end A106344

/-! ## A106344.P5597674313971724950

`(T(n-1,k-1)-T(n-2,k-1))*(T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A106344.P5597674313971724950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A106344.P5597674313971724950

namespace A106344

/-- `(T(n-1,k-1)-T(n-2,k-1))*(T(n-1,k-1)-T(n-2,k-1))` -/
def P5597674313971724950.Spec : Prop :=
  ∀ n, P5597674313971724950.a n = A106344 n

end A106344

/-! ## A106344.P9649657905092322520

`1-T(T(row(n)-2, col(n)-1), T(n-1,k-1))` with `a(0)=1`
-/

namespace A106344.P9649657905092322520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triAt a (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 1)) (SequenceMachineLib.triUpLeft a n)

end

end A106344.P9649657905092322520

namespace A106344

/-- `1-T(T(row(n)-2, col(n)-1), T(n-1,k-1))` -/
def P9649657905092322520.Spec : Prop :=
  ∀ n, P9649657905092322520.a n = A106344 n

end A106344

/-! ## A106344.P1019925000359093241

`A026729(n)%2`
-/

namespace A106344.P1019925000359093241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026729 n) 2

end

end A106344.P1019925000359093241

namespace A106344

/-- `A026729(n)%2` -/
def P1019925000359093241.Spec : Prop :=
  ∀ n, P1019925000359093241.a n = A106344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1019925000359093241.correct : P1019925000359093241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106344] [A106344.P1019925000359093241.a, A106344.P11695765319204098342.a] [A026729, A026729.P5007211458474426246.a]

end A106344

/-! ## A106344.P7894130928869329686

`A062110(n)%2`
-/

namespace A106344.P7894130928869329686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062110 n) 2

end

end A106344.P7894130928869329686

namespace A106344

/-- `A062110(n)%2` -/
def P7894130928869329686.Spec : Prop :=
  ∀ n, P7894130928869329686.a n = A106344 n

end A106344

/-! ## A106344.P11704640630107332603

`A099093(n)%2`
-/

namespace A106344.P11704640630107332603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A099093 n) 2

end

end A106344.P11704640630107332603

namespace A106344

/-- `A099093(n)%2` -/
def P11704640630107332603.Spec : Prop :=
  ∀ n, P11704640630107332603.a n = A106344 n

end A106344

/-! ## A106344.P16767795136836074652

`A099097(n)%2`
-/

namespace A106344.P16767795136836074652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A099097 n) 2

end

end A106344.P16767795136836074652

namespace A106344

/-- `A099097(n)%2` -/
def P16767795136836074652.Spec : Prop :=
  ∀ n, P16767795136836074652.a n = A106344 n

end A106344

/-! ## A106344.P5812855310809081872

`A106195(n)%2`
-/

namespace A106344.P5812855310809081872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106195 n) 2

end

end A106344.P5812855310809081872

namespace A106344

/-- `A106195(n)%2` -/
def P5812855310809081872.Spec : Prop :=
  ∀ n, P5812855310809081872.a n = A106344 n

end A106344

/-! ## A106344.P10750184179723014610

`A112883(n)%2`
-/

namespace A106344.P10750184179723014610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112883 n) 2

end

end A106344.P10750184179723014610

namespace A106344

/-- `A112883(n)%2` -/
def P10750184179723014610.Spec : Prop :=
  ∀ n, P10750184179723014610.a n = A106344 n

end A106344

/-! ## A106344.P15307649481557887847

`A113214(n)%2`
-/

namespace A106344.P15307649481557887847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113214 n) 2

end

end A106344.P15307649481557887847

namespace A106344

/-- `A113214(n)%2` -/
def P15307649481557887847.Spec : Prop :=
  ∀ n, P15307649481557887847.a n = A106344 n

end A106344

/-! ## A106344.P7101488324614563629

`A114164(n)%2`
-/

namespace A106344.P7101488324614563629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A114164 n) 2

end

end A106344.P7101488324614563629

namespace A106344

/-- `A114164(n)%2` -/
def P7101488324614563629.Spec : Prop :=
  ∀ n, P7101488324614563629.a n = A106344 n

end A106344

/-! ## A106344.P13700136985081041738

`A121574(n)%2`
-/

namespace A106344.P13700136985081041738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121574 n) 2

end

end A106344.P13700136985081041738

namespace A106344

/-- `A121574(n)%2` -/
def P13700136985081041738.Spec : Prop :=
  ∀ n, P13700136985081041738.a n = A106344 n

end A106344

/-!
# A106345: Diagonal sums of number triangle A106344.

The programs for A106345, the canonical program `A106345.P5973396729844530092` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106345 has offset 0).

The definition of A106345 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106345.P5973396729844530092

`A127830(n)-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A106345

/-- `A127830(n)-a(n-1)` -/
def P5973396729844530092.Spec : Prop :=
  ∀ n, P5973396729844530092.a n = A106345 n

theorem P5973396729844530092.correct : P5973396729844530092.Spec := by
  intro n
  simp only [A106345]

end A106345

/-! ## A106345.P8647925483247211030

`A004277(A127830(n))-A127830(2*n+1)`
-/

namespace A106345.P8647925483247211030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A127830 n).toNat - A127830 (2 * n + 1)

end

end A106345.P8647925483247211030

namespace A106345

/-- `A004277(A127830(n))-A127830(2*n+1)` -/
def P8647925483247211030.Spec : Prop :=
  ∀ n, P8647925483247211030.a n = A106345 n

end A106345

/-! ## A106345.P7051717387163330980

`A127830(2*n+3)-A127830(n+1)`
-/

namespace A106345.P7051717387163330980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127830 (2 * n + 3) - A127830 (n + 1)

end

end A106345.P7051717387163330980

namespace A106345

/-- `A127830(2*n+3)-A127830(n+1)` -/
def P7051717387163330980.Spec : Prop :=
  ∀ n, P7051717387163330980.a n = A106345 n

end A106345

/-! ## A106345.P2566922295896477674

`and(A119288(A058868(n)), A298567(n))`
-/

namespace A106345.P2566922295896477674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A119288 (A058868 n).toNat) (A298567 n)

end

end A106345.P2566922295896477674

namespace A106345

/-- `and(A119288(A058868(n)), A298567(n))` -/
def P2566922295896477674.Spec : Prop :=
  ∀ n, P2566922295896477674.a n = A106345 n

end A106345

/-!
# A106346: Inverse of number triangle A106344.

The programs for A106346, there is no canonical definition to state claims against.
-/

/-! ## A106346.P5719177876896897539

`A008683(∏{p}[A247023(n), A074148(#)])`
-/

namespace A106346.P5719177876896897539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247023 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, A074148 p).toNat

end

end A106346.P5719177876896897539

/-! ## A106346.P3288150226219332564

`A112690(A114153(n))`
-/

namespace A106346.P3288150226219332564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112690 (A114153 n).toNat

end

end A106346.P3288150226219332564

/-! ## A106346.P2250243055244890652

`A120474(A135893(n))`
-/

namespace A106346.P2250243055244890652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120474 (A135893 n).toNat

end

end A106346.P2250243055244890652

/-! ## A106346.P17762887220761608661

`A178948(A272099(n))`
-/

namespace A106346.P17762887220761608661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178948 (A272099 n).toNat

end

end A106346.P17762887220761608661

/-!
# A106347: A generalized Fredholm-Rueppel sequence.

The programs for A106347, the canonical program `A106347.P575279452453601450` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106347 has offset 0).

The definition of A106347 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106347.P575279452453601450

`Δ[floor(∑[xor(n, n+1)]/(n+1))]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106347

/-- `Δ[floor(∑[xor(n, n+1)]/(n+1))]` -/
def P575279452453601450.Spec : Prop :=
  ∀ n, P575279452453601450.a n = A106347 n

theorem P575279452453601450.correct : P575279452453601450.Spec := by
  intro n
  simp only [A106347]

end A106347

/-! ## A106347.P11691407054184479071

`-xor(1, (n*a(floor(n/2))+1)%2)` with `a(0)=1`
-/

namespace A106347.P11691407054184479071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -Int.xor 1 (Int.tmod ((n : ℤ) * a ⌊(n : ℚ) / 2⌋.toNat + 1) 2)

end

end A106347.P11691407054184479071

namespace A106347

/-- `-xor(1, (n*a(floor(n/2))+1)%2)` -/
def P11691407054184479071.Spec : Prop :=
  ∀ n, P11691407054184479071.a n = A106347 n

end A106347

/-! ## A106347.P8193417295412604551

`C(2, (n+2)/2^Δ[val(n+1, 2)])-char[2^n-1]`
-/

namespace A106347.P8193417295412604551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (SequenceMachineLib.roundAway ((n + 2 : ℚ) / (2 : ℚ) ^ ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℤ))).toNat : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A106347.P8193417295412604551

namespace A106347

/-- `C(2, (n+2)/2^Δ[val(n+1, 2)])-char[2^n-1]` -/
def P8193417295412604551.Spec : Prop :=
  ∀ n, P8193417295412604551.a n = A106347 n

end A106347

/-! ## A106347.P1655011130480988460

`ceil(Δ[sqrt(A127802(n))])`
-/

namespace A106347.P1655011130480988460
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A127802 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A106347.P1655011130480988460

namespace A106347

/-- `ceil(Δ[sqrt(A127802(n))])` -/
def P1655011130480988460.Spec : Prop :=
  ∀ n, P1655011130480988460.a n = A106347 n

end A106347

/-! ## A106347.P7779044976571297474

`ceil(atan(Δ[A099894(n)]))`
-/

namespace A106347.P7779044976571297474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (f1 (n + 1) - f1 n : ℝ)⌉

end

end A106347.P7779044976571297474

namespace A106347

/-- `ceil(atan(Δ[A099894(n)]))` -/
def P7779044976571297474.Spec : Prop :=
  ∀ n, P7779044976571297474.a n = A106347 n

end A106347

/-! ## A106347.P6638483449802966242

`ceil(Δ[sqrt(A069517(n+1))])`
-/

namespace A106347.P6638483449802966242
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A069517 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A106347.P6638483449802966242

namespace A106347

/-- `ceil(Δ[sqrt(A069517(n+1))])` -/
def P6638483449802966242.Spec : Prop :=
  ∀ n, P6638483449802966242.a n = A106347 n

end A106347

/-! ## A106347.P1215278439360848555

`Δ[floor(log2(A268717(n+2)))]`
-/

namespace A106347.P1215278439360848555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A268717 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A106347.P1215278439360848555

namespace A106347

/-- `Δ[floor(log2(A268717(n+2)))]` -/
def P1215278439360848555.Spec : Prop :=
  ∀ n, P1215278439360848555.a n = A106347 n

end A106347

/-! ## A106347.P6987735403607274705

`ceil(atan(Δ[A104117(n+1)]))`
-/

namespace A106347.P6987735403607274705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104117 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (f1 (n + 1) - f1 n : ℝ)⌉

end

end A106347.P6987735403607274705

namespace A106347

/-- `ceil(atan(Δ[A104117(n+1)]))` -/
def P6987735403607274705.Spec : Prop :=
  ∀ n, P6987735403607274705.a n = A106347 n

end A106347

/-! ## A106347.P14766594273565804246

`ceil(Δ[atan(A259346(n+1))])`
-/

namespace A106347.P14766594273565804246
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A259346 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A106347.P14766594273565804246

namespace A106347

/-- `ceil(Δ[atan(A259346(n+1))])` -/
def P14766594273565804246.Spec : Prop :=
  ∀ n, P14766594273565804246.a n = A106347 n

end A106347

/-! ## A106347.P4761051164106066562

`Δ[floor(log2(A054429(n+1)+1))]`
-/

namespace A106347.P4761051164106066562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A054429 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A106347.P4761051164106066562

namespace A106347

/-- `Δ[floor(log2(A054429(n+1)+1))]` -/
def P4761051164106066562.Spec : Prop :=
  ∀ n, P4761051164106066562.a n = A106347 n

end A106347

/-! ## A106347.P14638858559308549396

`Δ[floor(log2(A059894(n+1)+1))]`
-/

namespace A106347.P14638858559308549396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A059894 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A106347.P14638858559308549396

namespace A106347

/-- `Δ[floor(log2(A059894(n+1)+1))]` -/
def P14638858559308549396.Spec : Prop :=
  ∀ n, P14638858559308549396.a n = A106347 n

end A106347

/-! ## A106347.P1937706316131818438

`ceil(Δ[atan(A270306(2*(n+1)))])`
-/

namespace A106347.P1937706316131818438
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A270306 (2 * (n + 1)) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A106347.P1937706316131818438

namespace A106347

/-- `ceil(Δ[atan(A270306(2*(n+1)))])` -/
def P1937706316131818438.Spec : Prop :=
  ∀ n, P1937706316131818438.a n = A106347 n

end A106347

/-! ## A106347.P1102048521244019534

`Δ[A036987(n)+floor(log2(n+1))]`
-/

namespace A106347.P1102048521244019534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n + (Nat.log 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106347.P1102048521244019534

namespace A106347

/-- `Δ[A036987(n)+floor(log2(n+1))]` -/
def P1102048521244019534.Spec : Prop :=
  ∀ n, P1102048521244019534.a n = A106347 n

end A106347

/-! ## A106347.P11593812445500742572

`Δ[floor(log2(n+1)-A043529(n))]`
-/

namespace A106347.P11593812445500742572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (n + 1 : ℝ) - (A043529 n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106347.P11593812445500742572

namespace A106347

/-- `Δ[floor(log2(n+1)-A043529(n))]` -/
def P11593812445500742572.Spec : Prop :=
  ∀ n, P11593812445500742572.a n = A106347 n

end A106347

/-! ## A106347.P9277224988928078520

`Δ[floor(log2(n+1))-A043545(n)]`
-/

namespace A106347.P9277224988928078520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.log 2 (n + 1) : ℤ) - A043545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106347.P9277224988928078520

namespace A106347

/-- `Δ[floor(log2(n+1))-A043545(n)]` -/
def P9277224988928078520.Spec : Prop :=
  ∀ n, P9277224988928078520.a n = A106347 n

end A106347

/-! ## A106347.P5480945869604552844

`Δ[A014963(2*(n+1))+floor(log2(n+1))]`
-/

namespace A106347.P5480945869604552844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (2 * (n + 1)) + (Nat.log 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106347.P5480945869604552844

namespace A106347

/-- `Δ[A014963(2*(n+1))+floor(log2(n+1))]` -/
def P5480945869604552844.Spec : Prop :=
  ∀ n, P5480945869604552844.a n = A106347 n

end A106347

/-! ## A106347.P8977575072179468803

`Δ[floor(log2(lcm(n+1, A006530(3*(n+1)))))]`
-/

namespace A106347.P8977575072179468803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (Int.lcm (n + 1 : ℤ) (A006530 (3 * (n + 1))))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A106347.P8977575072179468803

namespace A106347

/-- `Δ[floor(log2(lcm(n+1, A006530(3*(n+1)))))]` -/
def P8977575072179468803.Spec : Prop :=
  ∀ n, P8977575072179468803.a n = A106347 n

end A106347

/-! ## A106347.P5012313011035492679

`ceil(Δ[sqrt(((2*n)^A001221(n+1))%4)])`
-/

namespace A106347.P5012313011035492679
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.tmod (SequenceMachineLib.roundAway ((2 * n : ℚ) ^ (A001221 (n + 1) : ℤ))) 4 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A106347.P5012313011035492679

namespace A106347

/-- `ceil(Δ[sqrt(((2*n)^A001221(n+1))%4)])` -/
def P5012313011035492679.Spec : Prop :=
  ∀ n, P5012313011035492679.a n = A106347 n

end A106347

/-! ## A106347.P1648505103140040100

`Δ[round(1/A006530(n+1))+floor(log2(n+1))]`
-/

namespace A106347.P1648505103140040100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A006530 (n + 1) : ℚ)) + (Nat.log 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106347.P1648505103140040100

namespace A106347

/-- `Δ[round(1/A006530(n+1))+floor(log2(n+1))]` -/
def P1648505103140040100.Spec : Prop :=
  ∀ n, P1648505103140040100.a n = A106347 n

end A106347

/-! ## A106347.P11808293738057662066

`Δ[ceil(log2((n+1)*or(1, A014963(4*(n+1)))))]`
-/

namespace A106347.P11808293738057662066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((n + 1 : ℤ) * Int.lor 1 (A014963 (4 * (n + 1))) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106347.P11808293738057662066

namespace A106347

/-- `Δ[ceil(log2((n+1)*or(1, A014963(4*(n+1)))))]` -/
def P11808293738057662066.Spec : Prop :=
  ∀ n, P11808293738057662066.a n = A106347 n

end A106347

/-!
# A106348: Partial sums of a generalized Fredholm-Rueppel sequence.

The programs for A106348, the canonical program `A106348.P9026464948843859635` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106348 has offset 0).

The definition of A106348 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106348.P15879220711312368973

`1+a(∑[char[or(2, n)]]-1)` with `a(0)=1, a(1)=0`
-/

namespace A106348.P15879220711312368973
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  1 + a (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A106348.P15879220711312368973

namespace A106348

/-- `1+a(∑[char[or(2, n)]]-1)` -/
def P15879220711312368973.Spec : Prop :=
  ∀ n, (P15879220711312368973.a n : ℤ) = A106348 n

end A106348

/-! ## A106348.P1757031096511538774

`a(∑[char[or(2, n+3)]])+1` with `a(0)=1, a(1)=0`
-/

namespace A106348.P1757031096511538774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (n + 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A106348.P1757031096511538774

namespace A106348

/-- `a(∑[char[or(2, n+3)]])+1` -/
def P1757031096511538774.Spec : Prop :=
  ∀ n, (P1757031096511538774.a n : ℤ) = A106348 n

end A106348

/-! ## A106348.P9026464948843859635

`a(∑[and(2, n)/2]-1)+1` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106348

/-- `a(∑[and(2, n)/2]-1)+1` -/
def P9026464948843859635.Spec : Prop :=
  ∀ n, (P9026464948843859635.a n : ℤ) = A106348 n

theorem P9026464948843859635.correct : P9026464948843859635.Spec := by
  intro n
  simp only [A106348]

end A106348

/-! ## A106348.P7154624914009658278

`a(∑[C(n, 2)%2]-1)+1` with `a(0)=1, a(1)=0`
-/

namespace A106348.P7154624914009658278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 % 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1

end

end A106348.P7154624914009658278

namespace A106348

/-- `a(∑[C(n, 2)%2]-1)+1` -/
def P7154624914009658278.Spec : Prop :=
  ∀ n, (P7154624914009658278.a n : ℤ) = A106348 n

end A106348

/-! ## A106348.P793587852675204315

`char[2^n-2]+floor(log2(n+2))-1`
-/

namespace A106348.P793587852675204315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + ((Nat.log 2 (n + 2) : ℤ) - 1)

end

end A106348.P793587852675204315

namespace A106348

/-- `char[2^n-2]+floor(log2(n+2))-1` -/
def P793587852675204315.Spec : Prop :=
  ∀ n, P793587852675204315.a n = A106348 n

end A106348

/-! ## A106348.P10914631644268054644

`∑[A106347(n)]`
-/

namespace A106348.P10914631644268054644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106348.P10914631644268054644

namespace A106348

/-- `∑[A106347(n)]` -/
def P10914631644268054644.Spec : Prop :=
  ∀ n, P10914631644268054644.a n = A106348 n

end A106348

/-! ## A106348.P6963271999512300543

`floor(log2(A082497(n+2)))`
-/

namespace A106348.P6963271999512300543
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A082497 (n + 2)).toNat

end

end A106348.P6963271999512300543

namespace A106348

/-- `floor(log2(A082497(n+2)))` -/
def P6963271999512300543.Spec : Prop :=
  ∀ n, (P6963271999512300543.a n : ℤ) = A106348 n

end A106348

/-! ## A106348.P10947369451645474361

`∑[ceil(Δ[A127802(n)/2])]`
-/

namespace A106348.P10947369451645474361
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127802 n : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f2 (n + 1) - f2 n⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106348.P10947369451645474361

namespace A106348

/-- `∑[ceil(Δ[A127802(n)/2])]` -/
def P10947369451645474361.Spec : Prop :=
  ∀ n, P10947369451645474361.a n = A106348 n

end A106348

/-! ## A106348.P12174943394036656178

`A032358(A164279(n+1))`
-/

namespace A106348.P12174943394036656178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032358 (A164279 (n + 1)).toNat

end

end A106348.P12174943394036656178

namespace A106348

/-- `A032358(A164279(n+1))` -/
def P12174943394036656178.Spec : Prop :=
  ∀ n, P12174943394036656178.a n = A106348 n

end A106348

/-! ## A106348.P14781627644210419387

`A145037(A142151(n+1))`
-/

namespace A106348.P14781627644210419387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A142151 (n + 1)).toNat

end

end A106348.P14781627644210419387

namespace A106348

/-- `A145037(A142151(n+1))` -/
def P14781627644210419387.Spec : Prop :=
  ∀ n, P14781627644210419387.a n = A106348 n

end A106348

/-! ## A106348.P632631713642431068

`A089398(A342126(n+1))`
-/

namespace A106348.P632631713642431068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089398 (A342126 (n + 1)).toNat

end

end A106348.P632631713642431068

namespace A106348

/-- `A089398(A342126(n+1))` -/
def P632631713642431068.Spec : Prop :=
  ∀ n, P632631713642431068.a n = A106348 n

end A106348

/-! ## A106348.P1244620165297045516

`A340251(A163380(n+1))`
-/

namespace A106348.P1244620165297045516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340251 (A163380 (n + 1)).toNat

end

end A106348.P1244620165297045516

namespace A106348

/-- `A340251(A163380(n+1))` -/
def P1244620165297045516.Spec : Prop :=
  ∀ n, P1244620165297045516.a n = A106348 n

end A106348

/-! ## A106348.P10656790747938511999

`A059939(A054429(n+2))`
-/

namespace A106348.P10656790747938511999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059939 (A054429 (n + 2)).toNat

end

end A106348.P10656790747938511999

namespace A106348

/-- `A059939(A054429(n+2))` -/
def P10656790747938511999.Spec : Prop :=
  ∀ n, P10656790747938511999.a n = A106348 n

end A106348

/-! ## A106348.P8887816091314410690

`A275849(A255567(n+2))`
-/

namespace A106348.P8887816091314410690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275849 (A255567 (n + 2)).toNat

end

end A106348.P8887816091314410690

namespace A106348

/-- `A275849(A255567(n+2))` -/
def P8887816091314410690.Spec : Prop :=
  ∀ n, P8887816091314410690.a n = A106348 n

end A106348

/-! ## A106348.P3104690704689373317

`A023416(A073137(n+1)+1)`
-/

namespace A106348.P3104690704689373317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A073137 (n + 1) + 1).toNat

end

end A106348.P3104690704689373317

namespace A106348

/-- `A023416(A073137(n+1)+1)` -/
def P3104690704689373317.Spec : Prop :=
  ∀ n, P3104690704689373317.a n = A106348 n

end A106348

/-! ## A106348.P15586266099741852104

`A000523(A004001(A073137(A153141(n+2))))`
-/

namespace A106348.P15586266099741852104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A004001 (A073137 (A153141 (n + 2)).toNat).toNat).toNat

end

end A106348.P15586266099741852104

namespace A106348

/-- `A000523(A004001(A073137(A153141(n+2))))` -/
def P15586266099741852104.Spec : Prop :=
  ∀ n, P15586266099741852104.a n = A106348 n

end A106348

/-!
# A106349: Primes indexed by semiprimes.

The programs for A106349, the canonical program `A106349.P13006647031590844046` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106349 has offset 1).

The definition of A106349 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001358, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A106349.P13006647031590844046

`A000040(A001358(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A106349

/-- `A000040(A001358(n+1))` -/
def P13006647031590844046.Spec : Prop :=
  ∀ n, P13006647031590844046.a n = A106349 (n + 1)

theorem P13006647031590844046.correct : P13006647031590844046.Spec := by
  intro n
  simp only [A106349, Nat.add_sub_cancel]

end A106349

/-! ## A106349.P8534638281680450497

`A122824(n+1)+A106350(n+1)`
-/

namespace A106349.P8534638281680450497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122824 (n + 1) + A106350 (n + 1)

end

end A106349.P8534638281680450497

namespace A106349

/-- `A122824(n+1)+A106350(n+1)` -/
def P8534638281680450497.Spec : Prop :=
  ∀ n, P8534638281680450497.a n = A106349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8534638281680450497.correct : P8534638281680450497.Spec := by
  intro n
  simp only [A106349, Nat.add_sub_cancel, A106349.P8534638281680450497.a, A106349.P13006647031590844046.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001358, A001358.P632087320844056370.a, A106350, A106350.P1932545184107851387.a, A122824, A122824.P11779817276326474124.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A106349

/-! ## A106349.P18162987171856837647

`p?[A339112(n+1)]`
-/

namespace A106349.P18162987171856837647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A106349.P18162987171856837647

namespace A106349

/-- `p?[A339112(n+1)]` -/
def P18162987171856837647.Spec : Prop :=
  ∀ n, P18162987171856837647.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P15907230971096022750

`A055670(A088707(n+1)-1)-1`
-/

namespace A106349.P15907230971096022750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A088707 (n + 1) - 1).toNat - 1

end

end A106349.P15907230971096022750

namespace A106349

/-- `A055670(A088707(n+1)-1)-1` -/
def P15907230971096022750.Spec : Prop :=
  ∀ n, P15907230971096022750.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P1253778921873792642

`A055670(eq[2, A317545(n+1)]+1)-1`
-/

namespace A106349.P1253778921873792642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 1

end

end A106349.P1253778921873792642

namespace A106349

/-- `A055670(eq[2, A317545(n+1)]+1)-1` -/
def P1253778921873792642.Spec : Prop :=
  ∀ n, P1253778921873792642.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P7761240993439679133

`A001749(eq[2, A001222(n+1)]+1)/4`
-/

namespace A106349.P7761240993439679133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) : ℚ) / 4

end

end A106349.P7761240993439679133

namespace A106349

/-- `A001749(eq[2, A001222(n+1)]+1)/4` -/
def P7761240993439679133.Spec : Prop :=
  ∀ n, P7761240993439679133.a n = (A106349 (n + 1) : ℚ)

end A106349

/-! ## A106349.P2260407069011544104

`A088982(A176193(n+1))`
-/

namespace A106349.P2260407069011544104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (A176193 (n + 1)).toNat

end

end A106349.P2260407069011544104

namespace A106349

/-- `A088982(A176193(n+1))` -/
def P2260407069011544104.Spec : Prop :=
  ∀ n, P2260407069011544104.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P6225951043465716266

`∩[A007821(n+1), A339112(n+1)]`
-/

namespace A106349.P6225951043465716266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106349.P6225951043465716266

namespace A106349

/-- `∩[A007821(n+1), A339112(n+1)]` -/
def P6225951043465716266.Spec : Prop :=
  ∀ n, (P6225951043465716266.a n : ℤ) = A106349 (n + 1)

end A106349

/-! ## A106349.P5831955052592094972

`A045319(A186621(n+1))`
-/

namespace A106349.P5831955052592094972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A186621 (n + 1)).toNat

end

end A106349.P5831955052592094972

namespace A106349

/-- `A045319(A186621(n+1))` -/
def P5831955052592094972.Spec : Prop :=
  ∀ n, P5831955052592094972.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P4286985306600244319

`A045344(A001358(n+1)-1)`
-/

namespace A106349.P4286985306600244319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A001358 (n + 1) - 1).toNat

end

end A106349.P4286985306600244319

namespace A106349

/-- `A045344(A001358(n+1)-1)` -/
def P4286985306600244319.Spec : Prop :=
  ∀ n, P4286985306600244319.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P18389181105811222420

`A065091(A001358(n+1)-1)`
-/

namespace A106349.P18389181105811222420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A001358 (n + 1) - 1).toNat

end

end A106349.P18389181105811222420

namespace A106349

/-- `A065091(A001358(n+1)-1)` -/
def P18389181105811222420.Spec : Prop :=
  ∀ n, P18389181105811222420.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P15001022758986553969

`A215848(A001358(n+1)-2)`
-/

namespace A106349.P15001022758986553969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (A001358 (n + 1) - 2).toNat

end

end A106349.P15001022758986553969

namespace A106349

/-- `A215848(A001358(n+1)-2)` -/
def P15001022758986553969.Spec : Prop :=
  ∀ n, P15001022758986553969.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P3942199459123288508

`∩[A004139(n+1), A339112(n+1)]`
-/

namespace A106349.P3942199459123288508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106349.P3942199459123288508

namespace A106349

/-- `∩[A004139(n+1), A339112(n+1)]` -/
def P3942199459123288508.Spec : Prop :=
  ∀ n, (P3942199459123288508.a n : ℤ) = A106349 (n + 1)

end A106349

/-! ## A106349.P11173694940271125865

`∩[A045319(n+1), A339112(n+1)]`
-/

namespace A106349.P11173694940271125865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106349.P11173694940271125865

namespace A106349

/-- `∩[A045319(n+1), A339112(n+1)]` -/
def P11173694940271125865.Spec : Prop :=
  ∀ n, (P11173694940271125865.a n : ℤ) = A106349 (n + 1)

end A106349

/-! ## A106349.P8341935743172585894

`∩[A045344(n+1), A339112(n+1)]`
-/

namespace A106349.P8341935743172585894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106349.P8341935743172585894

namespace A106349

/-- `∩[A045344(n+1), A339112(n+1)]` -/
def P8341935743172585894.Spec : Prop :=
  ∀ n, (P8341935743172585894.a n : ℤ) = A106349 (n + 1)

end A106349

/-! ## A106349.P2525908151640728881

`∩[A065091(n+1), A339112(n+1)]`
-/

namespace A106349.P2525908151640728881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106349.P2525908151640728881

namespace A106349

/-- `∩[A065091(n+1), A339112(n+1)]` -/
def P2525908151640728881.Spec : Prop :=
  ∀ n, (P2525908151640728881.a n : ℤ) = A106349 (n + 1)

end A106349

/-! ## A106349.P5459810130010608581

`A000040(Δ[A110208(n)])`
-/

namespace A106349.P5459810130010608581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (n + 1) - f1 n).toNat

end

end A106349.P5459810130010608581

namespace A106349

/-- `A000040(Δ[A110208(n)])` -/
def P5459810130010608581.Spec : Prop :=
  ∀ n, P5459810130010608581.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P9310155621594632790

`A008578(A088707(n+1))`
-/

namespace A106349.P9310155621594632790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A088707 (n + 1)).toNat

end

end A106349.P9310155621594632790

namespace A106349

/-- `A008578(A088707(n+1))` -/
def P9310155621594632790.Spec : Prop :=
  ∀ n, P9310155621594632790.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P6007289664142760703

`A006005(A001358(2*n+1-n))`
-/

namespace A106349.P6007289664142760703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A001358 (2 * n + 1 - n)).toNat

end

end A106349.P6007289664142760703

namespace A106349

/-- `A006005(A001358(2*n+1-n))` -/
def P6007289664142760703.Spec : Prop :=
  ∀ n, P6007289664142760703.a n = A106349 (n + 1)

end A106349

/-! ## A106349.P16516229664838898387

`∩[A000040(n+1), A339112(n+1)]`
-/

namespace A106349.P16516229664838898387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106349.P16516229664838898387

namespace A106349

/-- `∩[A000040(n+1), A339112(n+1)]` -/
def P16516229664838898387.Spec : Prop :=
  ∀ n, (P16516229664838898387.a n : ℤ) = A106349 (n + 1)

end A106349

/-!
# A106350: Semiprimes indexed by primes.

The programs for A106350, the canonical program `A106350.P1932545184107851387` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106350 has offset 1).

The definition of A106350 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001358, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A106350.P1932545184107851387

`A001358(A000040(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A106350

/-- `A001358(A000040(n+1))` -/
def P1932545184107851387.Spec : Prop :=
  ∀ n, P1932545184107851387.a n = A106350 (n + 1)

theorem P1932545184107851387.correct : P1932545184107851387.Spec := by
  intro n
  simp only [A106350, Nat.add_sub_cancel]

end A106350

/-! ## A106350.P12071472488004502973

`A106349(n+1)-A122824(n+1)`
-/

namespace A106350.P12071472488004502973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106349 (n + 1) - A122824 (n + 1)

end

end A106350.P12071472488004502973

namespace A106350

/-- `A106349(n+1)-A122824(n+1)` -/
def P12071472488004502973.Spec : Prop :=
  ∀ n, P12071472488004502973.a n = A106350 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12071472488004502973.correct : P12071472488004502973.Spec := by
  intro n
  simp only [A106350, Nat.add_sub_cancel, A106350.P12071472488004502973.a, A106350.P1932545184107851387.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001358, A001358.P632087320844056370.a, A106349, A106349.P13006647031590844046.a, A122824, A122824.P11779817276326474124.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A106350

/-! ## A106350.P16041381803909220546

`A001358(Δ[A007504(n)])`
-/

namespace A106350.P16041381803909220546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (f1 (n + 1) - f1 n).toNat

end

end A106350.P16041381803909220546

namespace A106350

/-- `A001358(Δ[A007504(n)])` -/
def P16041381803909220546.Spec : Prop :=
  ∀ n, P16041381803909220546.a n = A106350 (n + 1)

end A106350

/-! ## A106350.P7109825669467833892

`A176540(A008864(n+1))`
-/

namespace A106350.P7109825669467833892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (A008864 (n + 1)).toNat

end

end A106350.P7109825669467833892

namespace A106350

/-- `A176540(A008864(n+1))` -/
def P7109825669467833892.Spec : Prop :=
  ∀ n, P7109825669467833892.a n = A106350 (n + 1)

end A106350

/-! ## A106350.P2881049675419289356

`A186621(A008578(n+2))+1`
-/

namespace A106350.P2881049675419289356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (A008578 (n + 2)).toNat + 1

end

end A106350.P2881049675419289356

namespace A106350

/-- `A186621(A008578(n+2))+1` -/
def P2881049675419289356.Spec : Prop :=
  ∀ n, P2881049675419289356.a n = A106350 (n + 1)

end A106350

/-! ## A106350.P16668605039338569569

`A002808(A176193(A008578(n+2)))`
-/

namespace A106350.P16668605039338569569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A176193 (A008578 (n + 2)).toNat).toNat

end

end A106350.P16668605039338569569

namespace A106350

/-- `A002808(A176193(A008578(n+2)))` -/
def P16668605039338569569.Spec : Prop :=
  ∀ n, P16668605039338569569.a n = A106350 (n + 1)

end A106350

/-! ## A106350.P9245682898470631207

`A129767(A100484(n+1))`
-/

namespace A106350.P9245682898470631207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (A100484 (n + 1)).toNat

end

end A106350.P9245682898470631207

namespace A106350

/-- `A129767(A100484(n+1))` -/
def P9245682898470631207.Spec : Prop :=
  ∀ n, P9245682898470631207.a n = A106350 (n + 1)

end A106350

/-! ## A106350.P5454511439049184291

`A166133(A256563(A166133(A256561(n+1))))`
-/

namespace A106350.P5454511439049184291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166133 (A256563 (A166133 (A256561 (n + 1)).toNat).toNat).toNat

end

end A106350.P5454511439049184291

namespace A106350

/-- `A166133(A256563(A166133(A256561(n+1))))` -/
def P5454511439049184291.Spec : Prop :=
  ∀ n, P5454511439049184291.a n = A106350 (n + 1)

end A106350

/-!
# A106351: Triangle read by rows: T(n,k) = number of compositions of n into k parts such that no two adjacent parts are equal.

The programs for A106351, there is no canonical definition to state claims against.
-/

/-! ## A106351.P9255540569903460884

`A293595(n+1)+A007949(A294082(n+1))`
-/

namespace A106351.P9255540569903460884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293595 (n + 1) + A007949 (A294082 (n + 1)).toNat

end

end A106351.P9255540569903460884

/-! ## A106351.P13013499951557184880

`and(A179968(n+1), A180344(n+2))`
-/

namespace A106351.P13013499951557184880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A179968 (n + 1)) (A180344 (n + 2))

end

end A106351.P13013499951557184880

/-! ## A106351.P10313571075709564504

`and(A180279(n+1), A180344(n+2))`
-/

namespace A106351.P10313571075709564504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A180279 (n + 1)) (A180344 (n + 2))

end

end A106351.P10313571075709564504

/-! ## A106351.P10637931520144017166

`A353434(n)+A079978(A098436(n))`
-/

namespace A106351.P10637931520144017166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353434 n + A079978 (A098436 n).toNat

end

end A106351.P10637931520144017166

/-! ## A106351.P10616987665712130563

`and(A001222(A317644(n)), A286509(n))`
-/

namespace A106351.P10616987665712130563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001222 (A317644 n).toNat) (A286509 n)

end

end A106351.P10616987665712130563

/-!
# A106352: Number of compositions of n into 3 parts such that no two adjacent parts are equal.

The programs for A106352, the canonical program `A106352.P2753937757027141161` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106352 has offset 4).

The definition of A106352 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106352.P2753937757027141161

`∑[xor(1, n)+n%3]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106352

/-- `∑[xor(1, n)+n%3]` -/
def P2753937757027141161.Spec : Prop :=
  ∀ n, (P2753937757027141161.a n : ℤ) = A106352 (n + 4)

theorem P2753937757027141161.correct : P2753937757027141161.Spec := by
  intro n
  simp only [A106352, Nat.add_sub_cancel]

end A106352

/-! ## A106352.P18180725842393215084

`∑[n+1]-Δ[round(xor(1, n)/6)]`
-/

namespace A106352.P18180725842393215084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (f2 (n + 1) - f2 n)

end

end A106352.P18180725842393215084

namespace A106352

/-- `∑[n+1]-Δ[round(xor(1, n)/6)]` -/
def P18180725842393215084.Spec : Prop :=
  ∀ n, P18180725842393215084.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P18366709645385285696

`∑[∑[∑[ogf((1+x+4x^2)/(1+2x+2x^2+x^3))]]]`
-/

namespace A106352.P18366709645385285696
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 4] [1, 2, 2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106352.P18366709645385285696

namespace A106352

/-- `∑[∑[∑[ogf((1+x+4x^2)/(1+2x+2x^2+x^3))]]]` -/
def P18366709645385285696.Spec : Prop :=
  ∀ n, P18366709645385285696.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P4003929994945765237

`a(n-3)+xor(1, 3*n)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A106352.P4003929994945765237
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  a (n - 3) + Nat.xor 1 (3 * n)

end

end A106352.P4003929994945765237

namespace A106352

/-- `a(n-3)+xor(1, 3*n)` -/
def P4003929994945765237.Spec : Prop :=
  ∀ n, (P4003929994945765237.a n : ℤ) = A106352 (n + 4)

end A106352

/-! ## A106352.P12734262616535624091

`∑[a(gcd(2, n))+a(n-3)]` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A106352.P12734262616535624091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5] fun n f1 =>
  f1 (Nat.gcd 2 n) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106352.P12734262616535624091

namespace A106352

/-- `∑[a(gcd(2, n))+a(n-3)]` -/
def P12734262616535624091.Spec : Prop :=
  ∀ n, (P12734262616535624091.a n : ℤ) = A106352 (n + 4)

end A106352

/-! ## A106352.P9205642421124927008

`xor(1, n)+a(n-1)+(n+3)%3` with `a(0)=1`
-/

namespace A106352.P9205642421124927008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 1 n + (a (n - 1) + (n + 3) % 3)

end

end A106352.P9205642421124927008

namespace A106352

/-- `xor(1, n)+a(n-1)+(n+3)%3` -/
def P9205642421124927008.Spec : Prop :=
  ∀ n, (P9205642421124927008.a n : ℤ) = A106352 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P9205642421124927008.correct : P9205642421124927008.Spec := by
  sequence_tactic Tactics.keepers_merged [A106352] [A106352.P9205642421124927008.a, A106352.P2753937757027141161.f1, A106352.P2753937757027141161.a] []

end A106352

/-! ## A106352.P8258224365465347534

`2*(n+1)+a(n-2)-(n+1)%3` with `a(0)=1, a(1)=2`
-/

namespace A106352.P8258224365465347534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (2 * (n + 1) : ℤ) + (a (n - 2) - (((n + 1) % 3 : ℕ) : ℤ))

end

end A106352.P8258224365465347534

namespace A106352

/-- `2*(n+1)+a(n-2)-(n+1)%3` -/
def P8258224365465347534.Spec : Prop :=
  ∀ n, P8258224365465347534.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P6043372503541742855

`∑[A010872(n)+xor(1, n)]`
-/

namespace A106352.P6043372503541742855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 n + (Nat.xor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106352.P6043372503541742855

namespace A106352

/-- `∑[A010872(n)+xor(1, n)]` -/
def P6043372503541742855.Spec : Prop :=
  ∀ n, P6043372503541742855.a n = A106352 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6043372503541742855.correct : P6043372503541742855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106352] [A106352.P6043372503541742855.f1, A106352.P6043372503541742855.a, A106352.P2753937757027141161.f1, A106352.P2753937757027141161.a] [A010872, A010872.P9752549328412734763.a]

end A106352

/-! ## A106352.P5790463186857588352

`Δ[C(n+2, 3)-A008615(n)]`
-/

namespace A106352.P5790463186857588352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 : ℤ) - A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106352.P5790463186857588352

namespace A106352

/-- `Δ[C(n+2, 3)-A008615(n)]` -/
def P5790463186857588352.Spec : Prop :=
  ∀ n, P5790463186857588352.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P15344626547001231478

`A105770(n)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A106352.P15344626547001231478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  A105770 n - a (n - 3)

end

end A106352.P15344626547001231478

namespace A106352

/-- `A105770(n)-a(n-3)` -/
def P15344626547001231478.Spec : Prop :=
  ∀ n, P15344626547001231478.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P16478637217159763205

`A130481(n)+A084263(n)`
-/

namespace A106352.P16478637217159763205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130481 n + A084263 n

end

end A106352.P16478637217159763205

namespace A106352

/-- `A130481(n)+A084263(n)` -/
def P16478637217159763205.Spec : Prop :=
  ∀ n, P16478637217159763205.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P9034930373250138688

`Δ[A000292(n)-A008615(n)]`
-/

namespace A106352.P9034930373250138688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n - A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106352.P9034930373250138688

namespace A106352

/-- `Δ[A000292(n)-A008615(n)]` -/
def P9034930373250138688.Spec : Prop :=
  ∀ n, P9034930373250138688.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P3060082447561128733

`A384717(n+1)+A097063(n)`
-/

namespace A106352.P3060082447561128733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384717 (n + 1) + A097063 n

end

end A106352.P3060082447561128733

namespace A106352

/-- `A384717(n+1)+A097063(n)` -/
def P3060082447561128733.Spec : Prop :=
  ∀ n, P3060082447561128733.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P4451321995677902780

`A143101(n+1)-A000035(n)`
-/

namespace A106352.P4451321995677902780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143101 (n + 1) - A000035 n

end

end A106352.P4451321995677902780

namespace A106352

/-- `A143101(n+1)-A000035(n)` -/
def P4451321995677902780.Spec : Prop :=
  ∀ n, P4451321995677902780.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P14813773559855484064

`A000217(n+1)+A008615(n)-A008615(n+1)`
-/

namespace A106352.P14813773559855484064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A008615 n - A008615 (n + 1))

end

end A106352.P14813773559855484064

namespace A106352

/-- `A000217(n+1)+A008615(n)-A008615(n+1)` -/
def P14813773559855484064.Spec : Prop :=
  ∀ n, P14813773559855484064.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P17603557393776071039

`Δ[A027480(n)/3-A008615(n)]`
-/

namespace A106352.P17603557393776071039
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027480 n : ℚ) / 3 - (A008615 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A106352.P17603557393776071039

namespace A106352

/-- `Δ[A027480(n)/3-A008615(n)]` -/
def P17603557393776071039.Spec : Prop :=
  ∀ n, P17603557393776071039.a n = (A106352 (n + 4) : ℚ)

end A106352

/-! ## A106352.P15403486256829563251

`∑[A014681(n+1)]-A174784(n+1)²`
-/

namespace A106352.P15403486256829563251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A174784 (n + 1) ^ 2

end

end A106352.P15403486256829563251

namespace A106352

/-- `∑[A014681(n+1)]-A174784(n+1)²` -/
def P15403486256829563251.Spec : Prop :=
  ∀ n, P15403486256829563251.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P11477167088358758554

`A143101(n+1)+A004526(n)-A004526(n+1)`
-/

namespace A106352.P11477167088358758554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143101 (n + 1) + A004526 n - A004526 (n + 1)

end

end A106352.P11477167088358758554

namespace A106352

/-- `A143101(n+1)+A004526(n)-A004526(n+1)` -/
def P11477167088358758554.Spec : Prop :=
  ∀ n, P11477167088358758554.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P15674209564041607391

`A260699(n+1)+A008615(n)-A260160(n+1)`
-/

namespace A106352.P15674209564041607391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260699 (n + 1) + (A008615 n - A260160 (n + 1))

end

end A106352.P15674209564041607391

namespace A106352

/-- `A260699(n+1)+A008615(n)-A260160(n+1)` -/
def P15674209564041607391.Spec : Prop :=
  ∀ n, P15674209564041607391.a n = A106352 (n + 4)

end A106352

/-! ## A106352.P16019325081841984852

`A000035(n+1)+A000217(n+1)-A011655(n+1)`
-/

namespace A106352.P16019325081841984852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) + (A000217 (n + 1) - A011655 (n + 1))

end

end A106352.P16019325081841984852

namespace A106352

/-- `A000035(n+1)+A000217(n+1)-A011655(n+1)` -/
def P16019325081841984852.Spec : Prop :=
  ∀ n, P16019325081841984852.a n = A106352 (n + 4)

end A106352

/-!
# A106353: Number of compositions of n into 4 parts such that no two adjacent parts are equal.

The programs for A106353, the canonical program `A106353.P13267126976908709723` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106353 has offset 6).

The definition of A106353 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106353.P13267126976908709723

`ogf((2+4x+6x^2+4x^3+8x^4)/(1-x-x^2+2x^5-x^8-x^9+x^10))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106353

/-- `ogf((2+4x+6x^2+4x^3+8x^4)/(1-x-x^2+2x^5-x^8-x^9+x^10))` -/
def P13267126976908709723.Spec : Prop :=
  ∀ n, P13267126976908709723.a n = A106353 (n + 6)

theorem P13267126976908709723.correct : P13267126976908709723.Spec := by
  intro n
  simp only [A106353, Nat.add_sub_cancel]

end A106353

/-! ## A106353.P13886883822714946254

`record[A106351(∑[n+1]+4)]`
-/

namespace A106353.P13886883822714946254
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106351 (∑ j ∈ Finset.range (n + 1), f2 j + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106353.P13886883822714946254

namespace A106353

/-- `record[A106351(∑[n+1]+4)]` -/
def P13886883822714946254.Spec : Prop :=
  ∀ n, P13886883822714946254.a n = A106353 (n + 6)

end A106353

/-! ## A106353.P17914364813007703552

`A106351(A167499(n+4)-1)`
-/

namespace A106353.P17914364813007703552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106351 (A167499 (n + 4) - 1).toNat

end

end A106353.P17914364813007703552

namespace A106353

/-- `A106351(A167499(n+4)-1)` -/
def P17914364813007703552.Spec : Prop :=
  ∀ n, P17914364813007703552.a n = A106353 (n + 6)

end A106353

/-!
# A106354: Number of compositions of n into 5 parts such that no two adjacent parts are equal.

The programs for A106354, the canonical program `A106354.P657558914982740989` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106354 has offset 7).

The definition of A106354 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106354.P657558914982740989

`ogf((1+2x+11x^2+12x^3+23x^4+22x^5+21x^6+12x^7+16x^8)/(1-x-x^2+x^5+x^6+x^7-x^8-x^9-x^10+x^13+x^14-x^15))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106354

/-- `ogf((1+2x+11x^2+12x^3+23x^4+22x^5+21x^6+12x^7+16x^8)/(1-x-x^2+x^5+x^6+x^7-x^8-x^9-x^10+x^13+x^14-x^15))` -/
def P657558914982740989.Spec : Prop :=
  ∀ n, P657558914982740989.a n = A106354 (n + 7)

theorem P657558914982740989.correct : P657558914982740989.Spec := by
  intro n
  simp only [A106354, Nat.add_sub_cancel]

end A106354

/-! ## A106354.P10082396020564417026

`A106351(A167499(n+5))`
-/

namespace A106354.P10082396020564417026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106351 (A167499 (n + 5)).toNat

end

end A106354.P10082396020564417026

namespace A106354

/-- `A106351(A167499(n+5))` -/
def P10082396020564417026.Spec : Prop :=
  ∀ n, P10082396020564417026.a n = A106354 (n + 7)

end A106354

/-!
# A106355: Number of compositions of n into 6 parts such that no two adjacent parts are equal.

The programs for A106355, there is no canonical definition to state claims against.
-/

/-! ## A106355.P17053774677927735242

`A106351(A000124(n+8)+5)`
-/

namespace A106355.P17053774677927735242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106351 (A000124 (n + 8) + 5).toNat

end

end A106355.P17053774677927735242

/-!
# A106356: Triangle T(n,k) 0<=k<n : Number of compositions of n with k adjacent equal parts.

The programs for A106356, there is no canonical definition to state claims against.
-/

/-! ## A106356.P905620027302182544

`A091613(n+1)-A137579(A251761(n))`
-/

namespace A106356.P905620027302182544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091613 (n + 1) - A137579 (A251761 n).toNat

end

end A106356.P905620027302182544

/-! ## A106356.P14430421216230139045

`A091613(n+1)-A241831(A103961(A057977(n)))`
-/

namespace A106356.P14430421216230139045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091613 (n + 1) - A241831 (A103961 (A057977 n).toNat).toNat

end

end A106356.P14430421216230139045

/-!
# A106357: Number of compositions of n with exactly 1 adjacent equal pair of parts.

The programs for A106357, there is no canonical definition to state claims against.
-/

/-! ## A106357.P15470012377671154254

`A106356(∑[n+1]+2)`
-/

namespace A106357.P15470012377671154254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106356 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A106357.P15470012377671154254

/-!
# A106358: Number of compositions of n with exactly 2 adjacent equal parts (2 pairs or 1 triple.).

The programs for A106358, there is no canonical definition to state claims against.
-/

/-! ## A106358.P4257790006101177645

`A106356(∑[n+2]+4)`
-/

namespace A106358.P4257790006101177645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106356 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A106358.P4257790006101177645

/-!
# A106359: Number of compositions of n with exactly 3 adjacent equal parts.

The programs for A106359, there is no canonical definition to state claims against.
-/

/-! ## A106359.P3067742128199470612

`A106356(∑[n+3]+7)`
-/

namespace A106359.P3067742128199470612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106356 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A106359.P3067742128199470612

/-!
# A106360: Number of compositions of n with exactly 4 adjacent equal parts.

The programs for A106360, there is no canonical definition to state claims against.
-/

/-! ## A106360.P16863206589880990202

`A106356(∑[4+n]+11)`
-/

namespace A106360.P16863206589880990202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106356 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A106360.P16863206589880990202

/-!
# A106361: Number of rooted ordered trees where no branch is identical to its adjacent neighbor.

The programs for A106361, there is no canonical definition to state claims against.
-/

/-! ## A106361.P12857823163403770246

`A008616(A115098(n)+A001932(n))`
-/

namespace A106361.P12857823163403770246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A115098 n + A001932 n).toNat

end

end A106361.P12857823163403770246

/-! ## A106361.P13084316809017845674

`A008679(A074496(n)+A061815(n))`
-/

namespace A106361.P13084316809017845674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 (A074496 n + A061815 n).toNat

end

end A106361.P13084316809017845674

/-! ## A106361.P14982597006918065727

`A008618(A192484(n)+A017928(n))`
-/

namespace A106361.P14982597006918065727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A192484 n + A017928 n).toNat

end

end A106361.P14982597006918065727

/-! ## A106361.P14577897576984433458

`A017911(A196050(n!))`
-/

namespace A106361.P14577897576984433458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017911 (A196050 (Nat.factorial n)).toNat

end

end A106361.P14577897576984433458

/-!
# A106362: Number of rooted planar trees in which no branch is identical to its adjacent neighbor.

The programs for A106362, there is no canonical definition to state claims against.
-/

/-! ## A106362.P9614372667352835496

`A008617(6*A135307(n))`
-/

namespace A106362.P9614372667352835496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (6 * A135307 n).toNat

end

end A106362.P9614372667352835496

/-! ## A106362.P3775504600644590134

`A226762(A360233(n))`
-/

namespace A106362.P3775504600644590134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A360233 n).toNat

end

end A106362.P3775504600644590134

/-! ## A106362.P96126407621703936

`A008651(6*A218250(n))`
-/

namespace A106362.P96126407621703936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (6 * A218250 n).toNat

end

end A106362.P96126407621703936

/-! ## A106362.P13625341715823945576

`A005041(A000167(n)+A000130(n))`
-/

namespace A106362.P13625341715823945576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A000167 n + A000130 n).toNat

end

end A106362.P13625341715823945576

/-! ## A106362.P11360386015652554990

`A054404(A102543(n)+A075864(n))`
-/

namespace A106362.P11360386015652554990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054404 (A102543 n + A075864 n).toNat

end

end A106362.P11360386015652554990

/-!
# A106363: Planar trees where no branch is identical to its adjacent neighbor.

The programs for A106363, there is no canonical definition to state claims against.
-/

/-! ## A106363.P13165958337416943576

`A065710(A145267(n)+A046665(n+4))`
-/

namespace A106363.P13165958337416943576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065710 (A145267 n + A046665 (n + 4)).toNat

end

end A106363.P13165958337416943576

/-! ## A106363.P3792588780250321063

`A277903(A036987(n)+A003269(n)!)`
-/

namespace A106363.P3792588780250321063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277903 (A036987 n + (Nat.factorial (A003269 n).toNat : ℤ)).toNat

end

end A106363.P3792588780250321063

/-! ## A106363.P3667344886743580000

`or(A036987(n), A277903(A003269(n)!))`
-/

namespace A106363.P3667344886743580000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A036987 n) (A277903 (Nat.factorial (A003269 n).toNat))

end

end A106363.P3667344886743580000

/-! ## A106363.P1879523261801213045

`A000196(xor(A000034(n), A342966(n+2)))`
-/

namespace A106363.P1879523261801213045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.xor (A000034 n) (A342966 (n + 2))).toNat

end

end A106363.P1879523261801213045

/-!
# A106364: Mobiles (cycle rooted trees) where no branch is identical to its adjacent neighbor.

The programs for A106364, there is no canonical definition to state claims against.
-/

/-! ## A106364.P13933145308657850412

`A185714(A002387(n))+1`
-/

namespace A106364.P13933145308657850412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185714 (A002387 n).toNat + 1

end

end A106364.P13933145308657850412

/-! ## A106364.P12420427236520049505

`A166297(n)+A091322(A023422(n))`
-/

namespace A106364.P12420427236520049505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166297 n + A091322 (A023422 n).toNat

end

end A106364.P12420427236520049505

/-! ## A106364.P1891932011087975274

`A261104(A148325(n)-A349800(n))`
-/

namespace A106364.P1891932011087975274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A148325 n - A349800 n).toNat

end

end A106364.P1891932011087975274

/-! ## A106364.P5020951472356161636

`A034298(A204855(n))`
-/

namespace A106364.P5020951472356161636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034298 (A204855 n).toNat

end

end A106364.P5020951472356161636

/-! ## A106364.P13576283080187945709

`A325389(A030038(n))`
-/

namespace A106364.P13576283080187945709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325389 (A030038 n).toNat

end

end A106364.P13576283080187945709

/-!
# A106365: Number of necklaces with n beads of 3 colors, no 2 adjacent beads the same color.

The programs for A106365, the canonical program `A106365.P1754909470558632243` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106365 has offset 1).

The definition of A106365 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106365.P7025836819281728150

`A000031(n+1)+xor(1, A062157(n))`
-/

namespace A106365.P7025836819281728150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (n + 1) + Int.xor 1 (A062157 n)

end

end A106365.P7025836819281728150

namespace A106365

/-- `A000031(n+1)+xor(1, A062157(n))` -/
def P7025836819281728150.Spec : Prop :=
  ∀ n, P7025836819281728150.a n = A106365 (n + 1)

end A106365

/-! ## A106365.P9750351024499808661

`A008965(n+1)-(A000295(n)+n)%6+2`
-/

namespace A106365.P9750351024499808661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008965 (n + 1) - Int.tmod (A000295 n + (n : ℤ)) 6 + 2

end

end A106365.P9750351024499808661

namespace A106365

/-- `A008965(n+1)-(A000295(n)+n)%6+2` -/
def P9750351024499808661.Spec : Prop :=
  ∀ n, P9750351024499808661.a n = A106365 (n + 1)

end A106365

/-! ## A106365.P1754909470558632243

`A306896(A254667(n+1))/A254667(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A106365

/-- `A306896(A254667(n+1))/A254667(n+1)` -/
def P1754909470558632243.Spec : Prop :=
  ∀ n, P1754909470558632243.a n = (A106365 (n + 1) : ℚ)

end A106365

/-! ## A106365.P2061561361693517689

`A208535(∑[n+3]+1)`
-/

namespace A106365.P2061561361693517689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A106365.P2061561361693517689

namespace A106365

/-- `A208535(∑[n+3]+1)` -/
def P2061561361693517689.Spec : Prop :=
  ∀ n, P2061561361693517689.a n = A106365 (n + 1)

end A106365

/-! ## A106365.P14049477442767013252

`A298263(A026905(n+1))`
-/

namespace A106365.P14049477442767013252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298263 (A026905 (n + 1)).toNat

end

end A106365.P14049477442767013252

namespace A106365

/-- `A298263(A026905(n+1))` -/
def P14049477442767013252.Spec : Prop :=
  ∀ n, P14049477442767013252.a n = A106365 (n + 1)

end A106365

/-!
# A106366: Number of necklaces with n beads of 4 colors, no 2 adjacent beads the same color.

The programs for A106366, there is no canonical definition to state claims against.
-/

/-! ## A106366.P10613182669047424471

`A208535(A055998(n+2))`
-/

namespace A106366.P10613182669047424471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (A055998 (n + 2)).toNat

end

end A106366.P10613182669047424471

/-! ## A106366.P4316468899597151891

`A298264(A026905(n+1))`
-/

namespace A106366.P4316468899597151891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298264 (A026905 (n + 1)).toNat

end

end A106366.P4316468899597151891

/-!
# A106367: Number of necklaces with n beads of 5 colors, no 2 adjacent beads the same color.

The programs for A106367, there is no canonical definition to state claims against.
-/

/-! ## A106367.P17005072457773883181

`A208535(∑[n+1]+4*n+10)`
-/

namespace A106367.P17005072457773883181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (∑ j ∈ Finset.range (n + 1), f1 j + (4 * n + 10))

end

end A106367.P17005072457773883181

/-! ## A106367.P11837301923344275174

`A298265(A026905(n+1))`
-/

namespace A106367.P11837301923344275174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298265 (A026905 (n + 1)).toNat

end

end A106367.P11837301923344275174

/-!
# A106368: Necklaces with n beads of 6 colors, no 2 adjacent beads the same color.

The programs for A106368, there is no canonical definition to state claims against.
-/

/-! ## A106368.P15612986570453095127

`A208535(A052905(n+3))`
-/

namespace A106368.P15612986570453095127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (A052905 (n + 3)).toNat

end

end A106368.P15612986570453095127

/-! ## A106368.P7889748192199046382

`A298266(A026905(n+1))`
-/

namespace A106368.P7889748192199046382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298266 (A026905 (n + 1)).toNat

end

end A106368.P7889748192199046382

/-!
# A106369: Number of circular compositions of n such that no two adjacent parts are equal.

The programs for A106369, there is no canonical definition to state claims against.
-/

/-! ## A106369.P9028216802988939483

`2*A292906(n+1)-A292200(n+1)`
-/

namespace A106369.P9028216802988939483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A292906 (n + 1) - A292200 (n + 1)

end

end A106369.P9028216802988939483

/-! ## A106369.P322720304527543497

`A292906(n+1)+A292906(n+1)-ceil(A291941(n+1)/2)`
-/

namespace A106369.P322720304527543497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292906 (n + 1) + (A292906 (n + 1) - ⌈(A291941 (n + 1) : ℚ) / 2⌉)

end

end A106369.P322720304527543497

/-! ## A106369.P7265089747007931219

`A004277(A292906(n+1))-A292200(n+1)`
-/

namespace A106369.P7265089747007931219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A292906 (n + 1)).toNat - A292200 (n + 1)

end

end A106369.P7265089747007931219

/-! ## A106369.P3938519839100217806

`A004277(A292906(n+1))-ceil(A291941(n+1)/2)`
-/

namespace A106369.P3938519839100217806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A292906 (n + 1)).toNat - ⌈(A291941 (n + 1) : ℚ) / 2⌉

end

end A106369.P3938519839100217806

/-! ## A106369.P7374451687226853129

`A004277(A292906(n+1))-A123108(A291941(n+1)+1)`
-/

namespace A106369.P7374451687226853129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A292906 (n + 1)).toNat - A123108 (A291941 (n + 1) + 1).toNat

end

end A106369.P7374451687226853129

/-!
# A106370: Smallest b > 1 such that n contains no zeros in its base b representation.

The programs for A106370, there is no canonical definition to state claims against.
-/

/-! ## A106370.P14409536691250932435

`A273040(n+1)-A025466(A210021(n))`
-/

namespace A106370.P14409536691250932435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273040 (n + 1) - A025466 (A210021 n).toNat

end

end A106370.P14409536691250932435

/-! ## A106370.P16390948853730736923

`A012245(n+1)+A001221(A189894(n+1))`
-/

namespace A106370.P16390948853730736923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012245 (n + 1) + A001221 (A189894 (n + 1)).toNat

end

end A106370.P16390948853730736923

/-! ## A106370.P8708217972787811744

`A273040(n+1)-A102683(A187829(n+1))`
-/

namespace A106370.P8708217972787811744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273040 (n + 1) - A102683 (A187829 (n + 1)).toNat

end

end A106370.P8708217972787811744

/-! ## A106370.P10962298163751089216

`A007978(A046641(n+1)*A187829(n+1))`
-/

namespace A106370.P10962298163751089216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (A046641 (n + 1) * A187829 (n + 1)).toNat

end

end A106370.P10962298163751089216

/-! ## A106370.P1721855579704373940

`A211100(lt[A329585(3*n+1), n])`
-/

namespace A106370.P1721855579704373940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329585 (3 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A106370.P1721855579704373940

/-!
# A106371: Representation of n in base b, where b is minimal such that n contains no zeros: b = A106370(n).

The programs for A106371, there is no canonical definition to state claims against.
-/

/-! ## A106371.P16812850890269604109

`A037916(A052849(n)+2)`
-/

namespace A106371.P16812850890269604109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037916 (A052849 n + 2).toNat

end

end A106371.P16812850890269604109

/-! ## A106371.P15977305387286117538

`A289675(floor(log(A124827(3*(n+1)))))`
-/

namespace A106371.P15977305387286117538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289675 ⌊Real.log (A124827 (3 * (n + 1)) : ℝ)⌋.toNat

end

end A106371.P15977305387286117538

/-! ## A106371.P13169031213725013623

`A004719(A105424(n)+A008480(n+1))`
-/

namespace A106371.P13169031213725013623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A105424 n + A008480 (n + 1)).toNat

end

end A106371.P13169031213725013623

/-!
# A106372: Smallest number m containing no zeros in base n representation but at least one zero in all base b representations with 1<b<n.

The programs for A106372, there is no canonical definition to state claims against.
-/

/-! ## A106372.P5098082728387076430

`A106432(A049311(n+1))*A217538(n+1)`
-/

namespace A106372.P5098082728387076430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A049311 (n + 1)).toNat * A217538 (n + 1)

end

end A106372.P5098082728387076430

/-! ## A106372.P1780222809479416295

`A193896(A000075(n+1))`
-/

namespace A106372.P1780222809479416295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193896 (A000075 (n + 1)).toNat

end

end A106372.P1780222809479416295

/-! ## A106372.P12551886212957708454

`(n+1)*A181024(A006452(n))`
-/

namespace A106372.P12551886212957708454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A181024 (A006452 n).toNat

end

end A106372.P12551886212957708454

/-!
# A106376: Number of binary trees (each vertex has 0, or 1 left, or 1 right, or 2 children) with n edges and having all leaves at the same level.

The programs for A106376, there is no canonical definition to state claims against.
-/

/-! ## A106376.P12058302714978313306

`floor(root(A186831(n+1), 6))`
-/

namespace A106376.P12058302714978313306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A186831 (n + 1) : ℝ) ^ (1 / (6 : ℝ))⌋

end

end A106376.P12058302714978313306

/-! ## A106376.P8656141709130696604

`A092213(A001668(n))`
-/

namespace A106376.P8656141709130696604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092213 (A001668 n).toNat

end

end A106376.P8656141709130696604

/-!
# A106387: Numbers j such that 6j^2 + 6j + 1 = 11k.

The programs for A106387, the canonical program `A106387.P824698879860293871` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106387 has offset 1).

The definition of A106387 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106387.P10003175467266785017

`ogf((4+2x+5x^2)/(1-x-x^2+x^3))`
-/

namespace A106387.P10003175467266785017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, 5] [1, -1, -1, 1] n

end

end A106387.P10003175467266785017

namespace A106387

/-- `ogf((4+2x+5x^2)/(1-x-x^2+x^3))` -/
def P10003175467266785017.Spec : Prop :=
  ∀ n, P10003175467266785017.a n = A106387 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10003175467266785017.correct : P10003175467266785017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106387, Nat.add_sub_cancel, A106387.P10003175467266785017.a, A106387.P824698879860293871.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A106387

/-! ## A106387.P824698879860293871

`11*n-a(n-1)-1` with `a(0)=4`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106387

/-- `11*n-a(n-1)-1` -/
def P824698879860293871.Spec : Prop :=
  ∀ n, P824698879860293871.a n = A106387 (n + 1)

theorem P824698879860293871.correct : P824698879860293871.Spec := by
  intro n
  simp only [A106387, Nat.add_sub_cancel]

end A106387

/-! ## A106387.P15022018717427690463

`(22*(n+1)-7*(-1)^(n+1)-13)/4`
-/

namespace A106387.P15022018717427690463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((22 * (n + 1) : ℤ) - 7 * (-1) ^ (n + 1) - 13 : ℚ) / 4

end

end A106387.P15022018717427690463

namespace A106387

/-- `(22*(n+1)-7*(-1)^(n+1)-13)/4` -/
def P15022018717427690463.Spec : Prop :=
  ∀ n, P15022018717427690463.a n = (A106387 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15022018717427690463.correct : P15022018717427690463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A106387, Nat.add_sub_cancel, A106387.P15022018717427690463.a, A106387.P824698879860293871.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A106387, Nat.add_sub_cancel, A106387.P15022018717427690463.a, A106387.P824698879860293871.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A106387

/-! ## A106387.P10230460826121828933

`11+a(n-2)` with `a(0)=4, a(1)=6`
-/

namespace A106387.P10230460826121828933
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 6] fun n a =>
  11 + a (n - 2)

end

end A106387.P10230460826121828933

namespace A106387

/-- `11+a(n-2)` -/
def P10230460826121828933.Spec : Prop :=
  ∀ n, (P10230460826121828933.a n : ℤ) = A106387 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10230460826121828933.correct : P10230460826121828933.Spec := by
  sequence_tactic Tactics.keepers_merged [A106387] [A106387.P10230460826121828933.a, A106387.P824698879860293871.a] []

end A106387

/-! ## A106387.P9945012604891728911

`∑[11-a(n-1)]` with `a(0)=4, a(1)=2`
-/

namespace A106387.P9945012604891728911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  11 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106387.P9945012604891728911

namespace A106387

/-- `∑[11-a(n-1)]` -/
def P9945012604891728911.Spec : Prop :=
  ∀ n, P9945012604891728911.a n = A106387 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9945012604891728911.correct : P9945012604891728911.Spec := by
  sequence_tactic Tactics.keepers_merged [A106387] [A106387.P9945012604891728911.f1, A106387.P9945012604891728911.a, A106387.P824698879860293871.a] []

end A106387

/-! ## A106387.P9496537591440257365

`∑[∑[ogf((4+2x+5x^2)/(1+x))]]`
-/

namespace A106387.P9496537591440257365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, 5] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106387.P9496537591440257365

namespace A106387

/-- `∑[∑[ogf((4+2x+5x^2)/(1+x))]]` -/
def P9496537591440257365.Spec : Prop :=
  ∀ n, P9496537591440257365.a n = A106387 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9496537591440257365.correct : P9496537591440257365.Spec := by
  sequence_tactic Tactics.keepers_merged [A106387] [A106387.P9496537591440257365.f2, A106387.P9496537591440257365.f1, A106387.P9496537591440257365.a, A106387.P824698879860293871.a] []

end A106387

/-! ## A106387.P10375028132891721008

`∑[gcd(2, n)^3+1]-5`
-/

namespace A106387.P10375028132891721008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 3 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 5

end

end A106387.P10375028132891721008

namespace A106387

/-- `∑[gcd(2, n)^3+1]-5` -/
def P10375028132891721008.Spec : Prop :=
  ∀ n, P10375028132891721008.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P16769887662338324108

`xor(1, n)+3*comp[3*n]`
-/

namespace A106387.P16769887662338324108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 3 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A106387.P16769887662338324108

namespace A106387

/-- `xor(1, n)+3*comp[3*n]` -/
def P16769887662338324108.Spec : Prop :=
  ∀ n, (P16769887662338324108.a n : ℤ) = A106387 (n + 1)

end A106387

/-! ## A106387.P5519605590277184214

`∑[gcd(8, and(1, n))]+n-4`
-/

namespace A106387.P5519605590277184214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 8 (Nat.land 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ((n : ℤ) - 4)

end

end A106387.P5519605590277184214

namespace A106387

/-- `∑[gcd(8, and(1, n))]+n-4` -/
def P5519605590277184214.Spec : Prop :=
  ∀ n, P5519605590277184214.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P17504094300313643805

`record[lcm(3, n+1)]+xor(1, n)`
-/

namespace A106387.P17504094300313643805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + Nat.xor 1 n

end

end A106387.P17504094300313643805

namespace A106387

/-- `record[lcm(3, n+1)]+xor(1, n)` -/
def P17504094300313643805.Spec : Prop :=
  ∀ n, (P17504094300313643805.a n : ℤ) = A106387 (n + 1)

end A106387

/-! ## A106387.P6355508368995740371

`record[n-lcm(46, dr(n))]+4+n`
-/

namespace A106387.P6355508368995740371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.lcm 46 (SequenceMachineLib.digitalRoot (n : ℤ)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 4 + (n : ℤ)

end

end A106387.P6355508368995740371

namespace A106387

/-- `record[n-lcm(46, dr(n))]+4+n` -/
def P6355508368995740371.Spec : Prop :=
  ∀ n, P6355508368995740371.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P18363388355418334966

`xor(3, 6*n)+2-∑[char[2*n]]`
-/

namespace A106387.P18363388355418334966
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 (6 * n) + 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A106387.P18363388355418334966

namespace A106387

/-- `xor(3, 6*n)+2-∑[char[2*n]]` -/
def P18363388355418334966.Spec : Prop :=
  ∀ n, P18363388355418334966.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P4896513945935072834

`lt[dr(n+3)+n, n+3]+n-3`
-/

namespace A106387.P4896513945935072834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 3 : ℤ) + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) + ((n : ℤ) - 3)

end

end A106387.P4896513945935072834

namespace A106387

/-- `lt[dr(n+3)+n, n+3]+n-3` -/
def P4896513945935072834.Spec : Prop :=
  ∀ n, P4896513945935072834.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P3641792847901103309

`∑[A040019(n)]+n`
-/

namespace A106387.P3641792847901103309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040019 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A106387.P3641792847901103309

namespace A106387

/-- `∑[A040019(n)]+n` -/
def P3641792847901103309.Spec : Prop :=
  ∀ n, P3641792847901103309.a n = A106387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3641792847901103309.correct : P3641792847901103309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106387] [A106387.P3641792847901103309.f1, A106387.P3641792847901103309.a, A106387.P824698879860293871.a] [A040019, A040019.P14631200990410893863.a]

end A106387

/-! ## A106387.P9720314463377292016

`A156638(n+1)+n`
-/

namespace A106387.P9720314463377292016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156638 (n + 1) + (n : ℤ)

end

end A106387.P9720314463377292016

namespace A106387

/-- `A156638(n+1)+n` -/
def P9720314463377292016.Spec : Prop :=
  ∀ n, P9720314463377292016.a n = A106387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9720314463377292016.correct : P9720314463377292016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106387] [A106387.P9720314463377292016.a, A106387.P824698879860293871.a] [A156638, A156638.P14018531804375866489.a]

end A106387

/-! ## A106387.P8828358387669257747

`∑[dr(A040181(n))]+n`
-/

namespace A106387.P8828358387669257747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040181 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A106387.P8828358387669257747

namespace A106387

/-- `∑[dr(A040181(n))]+n` -/
def P8828358387669257747.Spec : Prop :=
  ∀ n, (P8828358387669257747.a n : ℤ) = A106387 (n + 1)

end A106387

/-! ## A106387.P18228825914081035869

`∑[dr(A040505(n))]+n`
-/

namespace A106387.P18228825914081035869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040505 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A106387.P18228825914081035869

namespace A106387

/-- `∑[dr(A040505(n))]+n` -/
def P18228825914081035869.Spec : Prop :=
  ∀ n, (P18228825914081035869.a n : ℤ) = A106387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18228825914081035869.correct : P18228825914081035869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106387] [A106387.P18228825914081035869.f1, A106387.P18228825914081035869.a, A106387.P824698879860293871.a] [A040505, A040505.P12877200073874983724.a]

end A106387

/-! ## A106387.P13720313749926688008

`∑[A023400(a(n-1))]` with `a(0)=4`
-/

namespace A106387.P13720313749926688008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A023400 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106387.P13720313749926688008

namespace A106387

/-- `∑[A023400(a(n-1))]` -/
def P13720313749926688008.Spec : Prop :=
  ∀ n, P13720313749926688008.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P3113544625248819773

`∑[A029688(a(n-1))]` with `a(0)=4`
-/

namespace A106387.P3113544625248819773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A029688 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106387.P3113544625248819773

namespace A106387

/-- `∑[A029688(a(n-1))]` -/
def P3113544625248819773.Spec : Prop :=
  ∀ n, P3113544625248819773.a n = A106387 (n + 1)

end A106387

/-! ## A106387.P8781977929881874062

`∑[A188933(a(n-1))]` with `a(0)=4`
-/

namespace A106387.P8781977929881874062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A188933 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106387.P8781977929881874062

namespace A106387

/-- `∑[A188933(a(n-1))]` -/
def P8781977929881874062.Spec : Prop :=
  ∀ n, P8781977929881874062.a n = A106387 (n + 1)

end A106387

/-!
# A106388: Numbers k such that 11k = 6j^2 + 6j + 1.

The programs for A106388, the canonical program `A106388.P1915075153446791332` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106388 has offset 1).

The definition of A106388 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106388.P1915075153446791332

`ogf((11+12x+86x^2+12x^3+11x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106388

/-- `ogf((11+12x+86x^2+12x^3+11x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P1915075153446791332.Spec : Prop :=
  ∀ n, P1915075153446791332.a n = A106388 (n + 1)

theorem P1915075153446791332.correct : P1915075153446791332.Spec := by
  intro n
  simp only [A106388, Nat.add_sub_cancel]

end A106388

/-! ## A106388.P8450295460673407355

`(66*(n+1)*n-21*(2*(n+1)-1)*(-1)^(n+1)+23)/4`
-/

namespace A106388.P8450295460673407355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((66 * (n + 1) * n : ℤ) - 21 * ((2 * (n + 1) : ℤ) - 1) * (-1) ^ (n + 1) + 23 : ℚ) / 4

end

end A106388.P8450295460673407355

namespace A106388

/-- `(66*(n+1)*n-21*(2*(n+1)-1)*(-1)^(n+1)+23)/4` -/
def P8450295460673407355.Spec : Prop :=
  ∀ n, P8450295460673407355.a n = (A106388 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8450295460673407355.correct : P8450295460673407355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106388, Nat.add_sub_cancel, A106388.P8450295460673407355.a, A106388.P1915075153446791332.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A106388

/-! ## A106388.P9611018495557512792

`12*A195313(n)+11`
-/

namespace A106388.P9611018495557512792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A195313 n + 11

end

end A106388.P9611018495557512792

namespace A106388

/-- `12*A195313(n)+11` -/
def P9611018495557512792.Spec : Prop :=
  ∀ n, P9611018495557512792.a n = A106388 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9611018495557512792.correct : P9611018495557512792.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106388, Nat.add_sub_cancel, A106388.P9611018495557512792.a, A106388.P1915075153446791332.a, A195313, A195313.P8546016590030402855.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [11, 12, 86, 12, 11] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A106388

/-! ## A106388.P11975595045030400517

`A195313(n)+A083511(n)`
-/

namespace A106388.P11975595045030400517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195313 n + A083511 n

end

end A106388.P11975595045030400517

namespace A106388

/-- `A195313(n)+A083511(n)` -/
def P11975595045030400517.Spec : Prop :=
  ∀ n, P11975595045030400517.a n = A106388 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11975595045030400517.correct : P11975595045030400517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106388] [A106388.P11975595045030400517.a, A106388.P1915075153446791332.a] [A083511, A083511.P12398400288618322435.a, A195313, A195313.P8546016590030402855.a]

end A106388

/-! ## A106388.P10662984449857243488

`A001057(n)+11*A036499(n+1)`
-/

namespace A106388.P10662984449857243488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n + 11 * A036499 (n + 1)

end

end A106388.P10662984449857243488

namespace A106388

/-- `A001057(n)+11*A036499(n+1)` -/
def P10662984449857243488.Spec : Prop :=
  ∀ n, P10662984449857243488.a n = A106388 (n + 1)

end A106388

/-! ## A106388.P14632397476682471110

`round(sqrt(A113338(n+1)*A179088(n+1)))`
-/

namespace A106388.P14632397476682471110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A113338 (n + 1) * A179088 (n + 1) : ℝ))

end

end A106388.P14632397476682471110

namespace A106388

/-- `round(sqrt(A113338(n+1)*A179088(n+1)))` -/
def P14632397476682471110.Spec : Prop :=
  ∀ n, P14632397476682471110.a n = A106388 (n + 1)

end A106388

/-! ## A106388.P9418195413726549534

`A168329(n+1)²+2*A119617(n+1)`
-/

namespace A106388.P9418195413726549534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168329 (n + 1) ^ 2 + 2 * A119617 (n + 1)

end

end A106388.P9418195413726549534

namespace A106388

/-- `A168329(n+1)²+2*A119617(n+1)` -/
def P9418195413726549534.Spec : Prop :=
  ∀ n, P9418195413726549534.a n = A106388 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9418195413726549534.correct : P9418195413726549534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106388] [A106388.P9418195413726549534.a, A106388.P1915075153446791332.a] [A119617, A119617.P16856769310404199857.a, A168329, A168329.P2037410286243037874.a]

end A106388

/-! ## A106388.P17716490707324028691

`A033428(A047221(n+1))-A135556(n+1)`
-/

namespace A106388.P17716490707324028691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 (A047221 (n + 1)).toNat - A135556 (n + 1)

end

end A106388.P17716490707324028691

namespace A106388

/-- `A033428(A047221(n+1))-A135556(n+1)` -/
def P17716490707324028691.Spec : Prop :=
  ∀ n, P17716490707324028691.a n = A106388 (n + 1)

end A106388

/-! ## A106388.P11532936100500512975

`A186424(A047243(n+1))+A028896(n)`
-/

namespace A106388.P11532936100500512975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186424 (A047243 (n + 1)).toNat + A028896 n

end

end A106388.P11532936100500512975

namespace A106388

/-- `A186424(A047243(n+1))+A028896(n)` -/
def P11532936100500512975.Spec : Prop :=
  ∀ n, P11532936100500512975.a n = A106388 (n + 1)

end A106388

/-! ## A106388.P4833166985947013274

`A017653(A195313(n))`
-/

namespace A106388.P4833166985947013274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017653 (A195313 n).toNat

end

end A106388.P4833166985947013274

namespace A106388

/-- `A017653(A195313(n))` -/
def P4833166985947013274.Spec : Prop :=
  ∀ n, P4833166985947013274.a n = A106388 (n + 1)

end A106388

/-!
# A106389: Numbers j such that 6j^2 + 6j + 1 = 13k.

The programs for A106389, the canonical program `A106389.P9531224548990535256` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106389 has offset 1).

The definition of A106389 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106389.P9531224548990535256

`ogf((1+10x+2x^2)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106389

/-- `ogf((1+10x+2x^2)/(1-x-x^2+x^3))` -/
def P9531224548990535256.Spec : Prop :=
  ∀ n, P9531224548990535256.a n = A106389 (n + 1)

theorem P9531224548990535256.correct : P9531224548990535256.Spec := by
  intro n
  simp only [A106389, Nat.add_sub_cancel]

end A106389

/-! ## A106389.P14453304234571518178

`13+a(n-2)` with `a(0)=1, a(1)=11`
-/

namespace A106389.P14453304234571518178
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 11] fun n a =>
  13 + a (n - 2)

end

end A106389.P14453304234571518178

namespace A106389

/-- `13+a(n-2)` -/
def P14453304234571518178.Spec : Prop :=
  ∀ n, (P14453304234571518178.a n : ℤ) = A106389 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14453304234571518178.correct : P14453304234571518178.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106389, Nat.add_sub_cancel, A106389.P14453304234571518178.a, A106389.P9531224548990535256.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A106389

/-! ## A106389.P9180947392330928003

`∑[abs(a(n-2))]` with `a(0)=1, a(1)=10, a(2)=3`
-/

namespace A106389.P9180947392330928003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 10, 3] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106389.P9180947392330928003

namespace A106389

/-- `∑[abs(a(n-2))]` -/
def P9180947392330928003.Spec : Prop :=
  ∀ n, (P9180947392330928003.a n : ℤ) = A106389 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9180947392330928003.correct : P9180947392330928003.Spec := by
  sequence_tactic Tactics.keepers_merged [A106389] [A106389.P9180947392330928003.f1, A106389.P9180947392330928003.a, A106389.P9531224548990535256.a] []

end A106389

/-! ## A106389.P11872353880439895746

`∑[13-a(n-1)]` with `a(0)=1, a(1)=10`
-/

namespace A106389.P11872353880439895746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n f1 =>
  13 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106389.P11872353880439895746

namespace A106389

/-- `∑[13-a(n-1)]` -/
def P11872353880439895746.Spec : Prop :=
  ∀ n, P11872353880439895746.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11872353880439895746.correct : P11872353880439895746.Spec := by
  sequence_tactic Tactics.keepers_merged [A106389] [A106389.P11872353880439895746.f1, A106389.P11872353880439895746.a, A106389.P9531224548990535256.a] []

end A106389

/-! ## A106389.P15507767076006533983

`∑[∑[ogf((1+10x+2x^2)/(1+x))]]`
-/

namespace A106389.P15507767076006533983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 2] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106389.P15507767076006533983

namespace A106389

/-- `∑[∑[ogf((1+10x+2x^2)/(1+x))]]` -/
def P15507767076006533983.Spec : Prop :=
  ∀ n, P15507767076006533983.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15507767076006533983.correct : P15507767076006533983.Spec := by
  sequence_tactic Tactics.keepers_merged [A106389] [A106389.P15507767076006533983.f2, A106389.P15507767076006533983.f1, A106389.P15507767076006533983.a, A106389.P9531224548990535256.a] []

end A106389

/-! ## A106389.P14535026548294434005

`∑[3+7*n%2]-2`
-/

namespace A106389.P14535026548294434005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + 7 * (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A106389.P14535026548294434005

namespace A106389

/-- `∑[3+7*n%2]-2` -/
def P14535026548294434005.Spec : Prop :=
  ∀ n, P14535026548294434005.a n = A106389 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14535026548294434005.correct : P14535026548294434005.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106389, Nat.add_sub_cancel, A106389.P14535026548294434005.f1, A106389.P14535026548294434005.a, A106389.P9531224548990535256.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A106389

/-! ## A106389.P14958171124225585590

`13-(char[1]-a(n-2))` with `a(0)=1, a(1)=11`
-/

namespace A106389.P14958171124225585590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  13 - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A106389.P14958171124225585590

namespace A106389

/-- `13-(char[1]-a(n-2))` -/
def P14958171124225585590.Spec : Prop :=
  ∀ n, P14958171124225585590.a n = A106389 (n + 1)

end A106389

/-! ## A106389.P13353087244385497738

`13*n-a(n-1)-1` with `a(0)=1`
-/

namespace A106389.P13353087244385497738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (13 * n : ℤ) - a (n - 1) - 1

end

end A106389.P13353087244385497738

namespace A106389

/-- `13*n-a(n-1)-1` -/
def P13353087244385497738.Spec : Prop :=
  ∀ n, P13353087244385497738.a n = A106389 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13353087244385497738.correct : P13353087244385497738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106389, Nat.add_sub_cancel, A106389.P13353087244385497738.a, A106389.P9531224548990535256.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A106389

/-! ## A106389.P5273620073344219498

`∑[gcd(8, 1-n²)]+2*n`
-/

namespace A106389.P5273620073344219498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 8 (1 - (n ^ 2 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * n

end

end A106389.P5273620073344219498

namespace A106389

/-- `∑[gcd(8, 1-n²)]+2*n` -/
def P5273620073344219498.Spec : Prop :=
  ∀ n, (P5273620073344219498.a n : ℤ) = A106389 (n + 1)

end A106389

/-! ## A106389.P11074539969090951826

`∑[gcd(2, n+1)^3+2]-2`
-/

namespace A106389.P11074539969090951826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1) ^ 3 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A106389.P11074539969090951826

namespace A106389

/-- `∑[gcd(2, n+1)^3+2]-2` -/
def P11074539969090951826.Spec : Prop :=
  ∀ n, P11074539969090951826.a n = A106389 (n + 1)

end A106389

/-! ## A106389.P6913339684931533271

`lt[dr(n+2)+n, n+3]+2*n+1`
-/

namespace A106389.P6913339684931533271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 2 : ℤ) + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + (2 * n + 1)

end

end A106389.P6913339684931533271

namespace A106389

/-- `lt[dr(n+2)+n, n+3]+2*n+1` -/
def P6913339684931533271.Spec : Prop :=
  ∀ n, (P6913339684931533271.a n : ℤ) = A106389 (n + 1)

end A106389

/-! ## A106389.P10169746050029263203

`∑[A010708(n)]-2`
-/

namespace A106389.P10169746050029263203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A106389.P10169746050029263203

namespace A106389

/-- `∑[A010708(n)]-2` -/
def P10169746050029263203.Spec : Prop :=
  ∀ n, P10169746050029263203.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10169746050029263203.correct : P10169746050029263203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106389] [A106389.P10169746050029263203.f1, A106389.P10169746050029263203.a, A106389.P9531224548990535256.a] [A010708, A010708.P3065615525529083594.a]

end A106389

/-! ## A106389.P1513149108908130684

`Δ[A195043(n)]+n`
-/

namespace A106389.P1513149108908130684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195043 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A106389.P1513149108908130684

namespace A106389

/-- `Δ[A195043(n)]+n` -/
def P1513149108908130684.Spec : Prop :=
  ∀ n, P1513149108908130684.a n = A106389 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1513149108908130684.correct : P1513149108908130684.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106389, Nat.add_sub_cancel, A106389.P1513149108908130684.f1, A106389.P1513149108908130684.a, A106389.P9531224548990535256.a, A195043, A195043.P11579484504942696166.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 10, 2] [1, -1, -1, 1] [1, -2, 0, 2, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 9, 1] [1, -2, 0, 2, -1] [1, -1, -1, 1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 9, 1] [1, -2, 0, 2, -1] [1, -1, -1, 1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A106389

/-! ## A106389.P6311658773067404861

`A175885(n+1)+n`
-/

namespace A106389.P6311658773067404861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175885 (n + 1) + (n : ℤ)

end

end A106389.P6311658773067404861

namespace A106389

/-- `A175885(n+1)+n` -/
def P6311658773067404861.Spec : Prop :=
  ∀ n, P6311658773067404861.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6311658773067404861.correct : P6311658773067404861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106389] [A106389.P6311658773067404861.a, A106389.P9531224548990535256.a] [A175885, A175885.P3656749870854080995.a]

end A106389

/-! ## A106389.P16648476309966823286

`∑[A010699(n)+1]-2`
-/

namespace A106389.P16648476309966823286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010699 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A106389.P16648476309966823286

namespace A106389

/-- `∑[A010699(n)+1]-2` -/
def P16648476309966823286.Spec : Prop :=
  ∀ n, P16648476309966823286.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16648476309966823286.correct : P16648476309966823286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106389] [A106389.P16648476309966823286.f1, A106389.P16648476309966823286.a, A106389.P9531224548990535256.a] [A010699, A010699.P9867133650461346763.a]

end A106389

/-! ## A106389.P12563432236980152870

`∑[A010689(n)+2]-2`
-/

namespace A106389.P12563432236980152870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010689 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A106389.P12563432236980152870

namespace A106389

/-- `∑[A010689(n)+2]-2` -/
def P12563432236980152870.Spec : Prop :=
  ∀ n, P12563432236980152870.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12563432236980152870.correct : P12563432236980152870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106389] [A106389.P12563432236980152870.f1, A106389.P12563432236980152870.a, A106389.P9531224548990535256.a] [A010689, A010689.P16581438155469219283.a]

end A106389

/-! ## A106389.P15016075610977437814

`∑[A083950(a(n-1))]` with `a(0)=1`
-/

namespace A106389.P15016075610977437814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A083950 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106389.P15016075610977437814

namespace A106389

/-- `∑[A083950(a(n-1))]` -/
def P15016075610977437814.Spec : Prop :=
  ∀ n, P15016075610977437814.a n = A106389 (n + 1)

end A106389

/-! ## A106389.P565075764954711355

`A177964(n+1)-(n+1)`
-/

namespace A106389.P565075764954711355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177964 (n + 1) - (n + 1 : ℤ)

end

end A106389.P565075764954711355

namespace A106389

/-- `A177964(n+1)-(n+1)` -/
def P565075764954711355.Spec : Prop :=
  ∀ n, P565075764954711355.a n = A106389 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P565075764954711355.correct : P565075764954711355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106389, Nat.add_sub_cancel, A106389.P565075764954711355.a, A106389.P9531224548990535256.a, A177964, A177964.P13256764084600717612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 10, 2] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A106389

/-! ## A106389.P356632753608801041

`A168337(n+1)+3*n`
-/

namespace A106389.P356632753608801041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168337 (n + 1) + (3 * n : ℤ)

end

end A106389.P356632753608801041

namespace A106389

/-- `A168337(n+1)+3*n` -/
def P356632753608801041.Spec : Prop :=
  ∀ n, P356632753608801041.a n = A106389 (n + 1)

end A106389

/-! ## A106389.P14803785710250787887

`A168198(n+1)+5*n`
-/

namespace A106389.P14803785710250787887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168198 (n + 1) + (5 * n : ℤ)

end

end A106389.P14803785710250787887

namespace A106389

/-- `A168198(n+1)+5*n` -/
def P14803785710250787887.Spec : Prop :=
  ∀ n, P14803785710250787887.a n = A106389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14803785710250787887.correct : P14803785710250787887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106389] [A106389.P14803785710250787887.a, A106389.P9531224548990535256.a] [A168198, A168198.P16334709488987974757.a]

end A106389

/-!
# A106390: Numbers k such that 13k = 6j^2 + 6j + 1.

The programs for A106390, the canonical program `A106390.P8381781536596345732` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106390 has offset 1).

The definition of A106390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A106390.P8381781536596345732

`ogf((1+60x+34x^2+60x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106390

/-- `ogf((1+60x+34x^2+60x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P8381781536596345732.Spec : Prop :=
  ∀ n, P8381781536596345732.a n = A106390 (n + 1)

theorem P8381781536596345732.correct : P8381781536596345732.Spec := by
  intro n
  simp only [A106390, Nat.add_sub_cancel]

end A106390

/-! ## A106390.P1211570985566449036

`(gcd(2, n+1)²+5*n)²-A219392(n+1)`
-/

namespace A106390.P1211570985566449036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd 2 (n + 1) ^ 2 + 5 * n) ^ 2 : ℤ) - A219392 (n + 1)

end

end A106390.P1211570985566449036

namespace A106390

/-- `(gcd(2, n+1)²+5*n)²-A219392(n+1)` -/
def P1211570985566449036.Spec : Prop :=
  ∀ n, P1211570985566449036.a n = A106390 (n + 1)

end A106390

/-! ## A106390.P7277479422933852833

`A001844(n)+7*A132356(n)`
-/

namespace A106390.P7277479422933852833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n + 7 * A132356 n

end

end A106390.P7277479422933852833

namespace A106390

/-- `A001844(n)+7*A132356(n)` -/
def P7277479422933852833.Spec : Prop :=
  ∀ n, P7277479422933852833.a n = A106390 (n + 1)

end A106390

/-! ## A106390.P15026719932096388444

`∑[A008458(n)*A010708(n)]-2`
-/

namespace A106390.P15026719932096388444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n * A010708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A106390.P15026719932096388444

namespace A106390

/-- `∑[A008458(n)*A010708(n)]-2` -/
def P15026719932096388444.Spec : Prop :=
  ∀ n, P15026719932096388444.a n = A106390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15026719932096388444.correct : P15026719932096388444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106390] [A106390.P15026719932096388444.f1, A106390.P15026719932096388444.a, A106390.P8381781536596345732.a] [A008458, A008458.P7339383310184415644.a, A010708, A010708.P3065615525529083594.a]

end A106390

/-! ## A106390.P6655895797155827660

`A273372(n+1)-A219392(n+1)`
-/

namespace A106390.P6655895797155827660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273372 (n + 1) - A219392 (n + 1)

end

end A106390.P6655895797155827660

namespace A106390

/-- `A273372(n+1)-A219392(n+1)` -/
def P6655895797155827660.Spec : Prop :=
  ∀ n, P6655895797155827660.a n = A106390 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6655895797155827660.correct : P6655895797155827660.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106390, Nat.add_sub_cancel, A106390.P6655895797155827660.a, A106390.P8381781536596345732.a, A219392, A219392.P10020349146204699886.a, A273372, A273372.P18405287860827872062.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 60, 34, 60, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 80, 38, 80, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 20, 4, 20] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A106390

/-! ## A106390.P7339466119980980667

`A219390(n+1)+A047522(n+1)²`
-/

namespace A106390.P7339466119980980667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219390 (n + 1) + A047522 (n + 1) ^ 2

end

end A106390.P7339466119980980667

namespace A106390

/-- `A219390(n+1)+A047522(n+1)²` -/
def P7339466119980980667.Spec : Prop :=
  ∀ n, P7339466119980980667.a n = A106390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7339466119980980667.correct : P7339466119980980667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106390] [A106390.P7339466119980980667.a, A106390.P8381781536596345732.a] [A047522, A047522.P11200324688418318861.a, A219390, A219390.P17150077939141016358.a, A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A106390

/-! ## A106390.P16416984747132044436

`A090771(n+1)²-A219392(n+1)`
-/

namespace A106390.P16416984747132044436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090771 (n + 1) ^ 2 - A219392 (n + 1)

end

end A106390.P16416984747132044436

namespace A106390

/-- `A090771(n+1)²-A219392(n+1)` -/
def P16416984747132044436.Spec : Prop :=
  ∀ n, P16416984747132044436.a n = A106390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16416984747132044436.correct : P16416984747132044436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A106390] [A106390.P16416984747132044436.a, A106390.P8381781536596345732.a] [A090771, A090771.P16871393916389809469.a, A219392, A219392.P10020349146204699886.a]

end A106390

/-! ## A106390.P8863085520102233859

`A047336(n+1)*A175886(n+1)-A219389(n+1)`
-/

namespace A106390.P8863085520102233859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047336 (n + 1) * A175886 (n + 1) - A219389 (n + 1)

end

end A106390.P8863085520102233859

namespace A106390

/-- `A047336(n+1)*A175886(n+1)-A219389(n+1)` -/
def P8863085520102233859.Spec : Prop :=
  ∀ n, P8863085520102233859.a n = A106390 (n + 1)

end A106390

/-! ## A106390.P9572874060710805075

`∑[A298036(n*A010708(n))]`
-/

namespace A106390.P9572874060710805075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298036 ((n : ℤ) * A010708 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106390.P9572874060710805075

namespace A106390

/-- `∑[A298036(n*A010708(n))]` -/
def P9572874060710805075.Spec : Prop :=
  ∀ n, P9572874060710805075.a n = A106390 (n + 1)

end A106390

/-! ## A106390.P14069909060382611633

`∑[A008458(n*A010708(n))]`
-/

namespace A106390.P14069909060382611633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 ((n : ℤ) * A010708 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106390.P14069909060382611633

namespace A106390

/-- `∑[A008458(n*A010708(n))]` -/
def P14069909060382611633.Spec : Prop :=
  ∀ n, P14069909060382611633.a n = A106390 (n + 1)

end A106390

/-!
# A106391: A "cosh transform" of binomial(2n,n-1).

The programs for A106391, the canonical program `A106391.P13549094547017150546` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106391 has offset 0).

The definition of A106391 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106391.P13549094547017150546

`A102319(n)-A102318(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A106391

/-- `A102319(n)-A102318(n)` -/
def P13549094547017150546.Spec : Prop :=
  ∀ n, P13549094547017150546.a n = A106391 n

theorem P13549094547017150546.correct : P13549094547017150546.Spec := by
  intro n
  simp only [A106391]

end A106391

/-! ## A106391.P7595886355400324475

`A057354(A151136(n))`
-/

namespace A106391.P7595886355400324475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (A151136 n).toNat

end

end A106391.P7595886355400324475

namespace A106391

/-- `A057354(A151136(n))` -/
def P7595886355400324475.Spec : Prop :=
  ∀ n, P7595886355400324475.a n = A106391 n

end A106391

/-! ## A106391.P1693141546596212562

`A180639(A397147(n+2))`
-/

namespace A106391.P1693141546596212562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180639 (A397147 (n + 2)).toNat

end

end A106391.P1693141546596212562

namespace A106391

/-- `A180639(A397147(n+2))` -/
def P1693141546596212562.Spec : Prop :=
  ∀ n, P1693141546596212562.a n = A106391 n

end A106391

/-!
# A106392: Expansion of 1/(1 - 6*x + 10*x^2).

The programs for A106392, the canonical program `A106392.P4753761336017538630` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106392 has offset 0).

The definition of A106392 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+10x^2))` (program `A106392.P4753761336017538630`, by `A106392.P4753761336017538630.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A106392.P4753761336017538630

`ogf(1/(1-6x+10x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106392

/-- `ogf(1/(1-6x+10x^2))` -/
def P4753761336017538630.Spec : Prop :=
  ∀ n, P4753761336017538630.a n = A106392 n

theorem P4753761336017538630.correct : P4753761336017538630.Spec := by
  intro n
  simp only [A106392]

end A106392

/-! ## A106392.P9724999714096263167

`6*a(n-1)-10*a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A106392.P9724999714096263167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  6 * a (n - 1) - 10 * a (n - 2)

end

end A106392.P9724999714096263167

namespace A106392

/-- `6*a(n-1)-10*a(n-2)` -/
def P9724999714096263167.Spec : Prop :=
  ∀ n, P9724999714096263167.a n = A106392 n

/-- Found by the tactic `generating_function`. -/
theorem P9724999714096263167.correct : P9724999714096263167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106392, Nat.add_sub_cancel, A106392.P9724999714096263167.a, A106392.P4753761336017538630.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A106392

/-!
# A106393: Expansion of 1/(1 - 8*x + 17*x^2).

The programs for A106393, the canonical program `A106393.P2432681876309489030` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106393 has offset 0).

The definition of A106393 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+17x^2))` (program `A106393.P2432681876309489030`, by `A106393.P2432681876309489030.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A106393.P2432681876309489030

`ogf(1/(1-8x+17x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A106393

/-- `ogf(1/(1-8x+17x^2))` -/
def P2432681876309489030.Spec : Prop :=
  ∀ n, P2432681876309489030.a n = A106393 n

theorem P2432681876309489030.correct : P2432681876309489030.Spec := by
  intro n
  simp only [A106393]

end A106393

/-! ## A106393.P9319359515427048273

`8*a(n-1)-17*a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A106393.P9319359515427048273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  8 * a (n - 1) - 17 * a (n - 2)

end

end A106393.P9319359515427048273

namespace A106393

/-- `8*a(n-1)-17*a(n-2)` -/
def P9319359515427048273.Spec : Prop :=
  ∀ n, P9319359515427048273.a n = A106393 n

/-- Found by the tactic `generating_function`. -/
theorem P9319359515427048273.correct : P9319359515427048273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A106393, Nat.add_sub_cancel, A106393.P9319359515427048273.a, A106393.P2432681876309489030.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A106393

/-! ## A106393.P2033323738778276473

`record[abs(A076346(n+3))]`
-/

namespace A106393.P2033323738778276473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A076346 (n + 3)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A106393.P2033323738778276473

namespace A106393

/-- `record[abs(A076346(n+3))]` -/
def P2033323738778276473.Spec : Prop :=
  ∀ n, P2033323738778276473.a n = A106393 n

end A106393

/-!
# A106394: Table read by rows, where n-th row is denominators of Egyptian fraction, derived using the greedy algorithm, of the n-th harmonic number (Sum_{k=1..n} 1/k).

The programs for A106394, there is no canonical definition to state claims against.
-/

/-! ## A106394.P96026904854481513

`gcd(A010848(A143658(n)), A059300(n))`
-/

namespace A106394.P96026904854481513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010848 (A143658 n).toNat) (A059300 n)

end

end A106394.P96026904854481513

/-!
# A106395: a(n) = sum of terms of n-th row of A106394.

The programs for A106395, there is no canonical definition to state claims against.
-/

/-! ## A106395.P7173705908339058316

`A274262(a(n-1)-n+1)+2^n` with `a(0)=1`
-/

namespace A106395.P7173705908339058316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A274262 (a (n - 1) - (n : ℤ) + 1).toNat + (2 ^ n : ℤ)

end

end A106395.P7173705908339058316

/-! ## A106395.P13146650909274938565

`∑[A086671(∑[A006057(n)])]`
-/

namespace A106395.P13146650909274938565
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086671 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106395.P13146650909274938565

/-!
# A106396: Triangle read by rows, generated from the Narayana triangle as a matrix.

The programs for A106396, there is no canonical definition to state claims against.
-/

/-! ## A106396.P16724360566817535853

`A137940(∑[char[∑[n]]]²-n)`
-/

namespace A106396.P16724360566817535853
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137940 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A106396.P16724360566817535853

/-!
# A106397: Binomial transform of Mertens's function sequence A002321.

The programs for A106397, the canonical program `A106397.P15714258252440772426` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A106397 has offset 0).

The definition of A106397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A106397.P15714258252440772426

`∑{#}[n, C(n, #)*A002321(#+1)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A106397

/-- `∑{#}[n, C(n, #)*A002321(#+1)]` -/
def P15714258252440772426.Spec : Prop :=
  ∀ n, P15714258252440772426.a n = A106397 n

theorem P15714258252440772426.correct : P15714258252440772426.Spec := by
  intro n
  simp only [A106397]

end A106397

/-! ## A106397.P9414930439550664230

`1-A172471(A082134(n))+n`
-/

namespace A106397.P9414930439550664230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A172471 (A082134 n).toNat + (n : ℤ)

end

end A106397.P9414930439550664230

namespace A106397

/-- `1-A172471(A082134(n))+n` -/
def P9414930439550664230.Spec : Prop :=
  ∀ n, P9414930439550664230.a n = A106397 n

end A106397

/-! ## A106397.P7046988314955857267

`∑[2-A137735(A222660(n+2))]`
-/

namespace A106397.P7046988314955857267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A137735 (A222660 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A106397.P7046988314955857267

namespace A106397

/-- `∑[2-A137735(A222660(n+2))]` -/
def P7046988314955857267.Spec : Prop :=
  ∀ n, P7046988314955857267.a n = A106397 n

end A106397

/-! ## A106397.P5491260079384244996

`record[A035363(n)]-A395405(n+1)`
-/

namespace A106397.P5491260079384244996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A395405 (n + 1)

end

end A106397.P5491260079384244996

namespace A106397

/-- `record[A035363(n)]-A395405(n+1)` -/
def P5491260079384244996.Spec : Prop :=
  ∀ n, P5491260079384244996.a n = A106397 n

end A106397

/-!
# A106399: Binomial transform of A100060.

The programs for A106399, there is no canonical definition to state claims against.
-/

/-! ## A106399.P11908932050145374371

`∑{#}[n, C(n, #)*A100060(#+1)]`
-/

namespace A106399.P11908932050145374371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A100060 (k + 1)

end

end A106399.P11908932050145374371

/-! ## A106399.P7983180197735928601

`ceil(2^(n-1))-A282845(A051022(n))`
-/

namespace A106399.P7983180197735928601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A282845 (A051022 n).toNat

end

end A106399.P7983180197735928601

/-! ## A106399.P14361363526303988195

`A005041(A110281(n)+A014138(n))`
-/

namespace A106399.P14361363526303988195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A110281 n + A014138 n).toNat

end

end A106399.P14361363526303988195

/-! ## A106399.P2750299223338882710

`A073188(A014137(n)-A072642(n))`
-/

namespace A106399.P2750299223338882710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073188 (A014137 n - A072642 n).toNat

end

end A106399.P2750299223338882710

/-! ## A106399.P608193565520565912

`A295866(A061534(n))`
-/

namespace A106399.P608193565520565912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295866 (A061534 n).toNat

end

end A106399.P608193565520565912

