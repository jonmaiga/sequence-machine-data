import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A090500: Sums described in A090499.

The programs for A090500, there is no canonical definition to state claims against.
-/

/-! ## A090500.P1478351700653845491

`∑{#}[A090499(n+2)-1-A090499(n+1), A000005(#+A090499(n+1))]`
-/

namespace A090500.P1478351700653845491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (n + 2) - 1 - A090499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A000005 ((k : ℤ) + A090499 (n + 1)).toNat

end

end A090500.P1478351700653845491

/-! ## A090500.P1259775994840110460

`Δ[A006218(A090499(1+n)-1)]`
-/

namespace A090500.P1259775994840110460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (A090499 (1 + n) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090500.P1259775994840110460

/-!
# A090501: Group the natural numbers as in A090499; sequence gives the number of members in each group.

The programs for A090501, there is no canonical definition to state claims against.
-/

/-! ## A090501.P11614580654441080114

`A090499(n+2)-A090499(n+1)`
-/

namespace A090501.P11614580654441080114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (n + 2) - A090499 (n + 1)

end

end A090501.P11614580654441080114

/-! ## A090501.P7595452261085740271

`Δ[A090499(1+n)]`
-/

namespace A090501.P7595452261085740271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090501.P7595452261085740271

/-! ## A090501.P8296404946718213091

`Δ[record[A090499(A116549(n))]]`
-/

namespace A090501.P8296404946718213091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (A116549 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090501.P8296404946718213091

/-! ## A090501.P12583916517145022707

`Δ[record[A090499(A126759(n))]]`
-/

namespace A090501.P12583916517145022707
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090501.P12583916517145022707

/-! ## A090501.P4625904330794677018

`Δ[record[A090499(A154958(n))]]`
-/

namespace A090501.P4625904330794677018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (A154958 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090501.P4625904330794677018

/-! ## A090501.P15694054969413197619

`Δ[record[A090499(A193592(n))]]`
-/

namespace A090501.P15694054969413197619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090499 (A193592 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090501.P15694054969413197619

/-!
# A090502: Numbers k such that tau(k) = tau(k-1) + tau(k+1).

The programs for A090502, there is no canonical definition to state claims against.
-/

/-! ## A090502.P3061437967136933595

`∩[A075027(n+1), A190612(n+1)]`
-/

namespace A090502.P3061437967136933595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075027 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090502.P3061437967136933595

/-! ## A090502.P5290484503750600145

`A020725(eq[-A096737(n+1), A051951(n)])`
-/

namespace A090502.P5290484503750600145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A096737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A090502.P5290484503750600145

/-! ## A090502.P764981548767568052

`A065475(eq[-A096737(n+1), A051951(n)])`
-/

namespace A090502.P764981548767568052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A096737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A090502.P764981548767568052

/-! ## A090502.P10728190249346489269

`eq[-A096737(A028310(n)+1), A051951(n)]+1`
-/

namespace A090502.P10728190249346489269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A096737 (A028310 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051951 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A090502.P10728190249346489269

/-! ## A090502.P2232210571844398551

`eq[-A096737(A023533(n)+1+n), A051951(n)]+1`
-/

namespace A090502.P2232210571844398551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A096737 (A023533 n + 1 + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051951 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A090502.P2232210571844398551

/-! ## A090502.P14038843431688217627

`eq[A096737(n+1), A341062(A028310(n))]`
-/

namespace A090502.P14038843431688217627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A090502.P14038843431688217627

/-! ## A090502.P13432213348549644031

`eq[A051950(A233583(n+1)), A096737(n+1)]`
-/

namespace A090502.P13432213348549644031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051950 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096737 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A090502.P13432213348549644031

/-!
# A090503: Number of hyperplanes in a finite projective space (of some dimension d over some finite field of order q).

The programs for A090503, there is no canonical definition to state claims against.
-/

/-! ## A090503.P6132889173983690084

`∩[A053696(n+1), A258777(n+1)]`
-/

namespace A090503.P6132889173983690084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090503.P6132889173983690084

/-! ## A090503.P16442927373135933707

`∩[A053696(n+1), A359415(n+1)]`
-/

namespace A090503.P16442927373135933707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090503.P16442927373135933707

/-! ## A090503.P7574759358680667424

`filter[A053696(n+1), A305387(#)]`
-/

namespace A090503.P7574759358680667424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053696 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A305387 (f1 j).toNat = 1) n)

end

end A090503.P7574759358680667424

/-! ## A090503.P458824893165889731

`∩[A053696(n+1), A354581(n)]`
-/

namespace A090503.P458824893165889731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354581 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090503.P458824893165889731

/-!
# A090504: Beginning with 1, numbers such that the differences a(k)-a(k-1) are distinct and every concatenation n>1 is prime.

The programs for A090504, there is no canonical definition to state claims against.
-/

/-! ## A090504.P15781802908497135316

`A056239(A333093(n))+A015128(n)`
-/

namespace A090504.P15781802908497135316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A333093 n).toNat + A015128 n

end

end A090504.P15781802908497135316

/-! ## A090504.P3746034368843776858

`A128770(n)+A056239(A333093(n))`
-/

namespace A090504.P3746034368843776858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128770 n + A056239 (A333093 n).toNat

end

end A090504.P3746034368843776858

/-!
# A090506: Least number beginning with n such that every concatenation is a prime.

The programs for A090506, there is no canonical definition to state claims against.
-/

/-! ## A090506.P3083524778583435851

`A082433(xor(A000005(3*n+1), A265114(n+1)))`
-/

namespace A090506.P3083524778583435851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082433 (Int.xor (A000005 (3 * n + 1)) (A265114 (n + 1))).toNat

end

end A090506.P3083524778583435851

/-!
# A090513: Least m exceeding the previous term such that the concatenation mnm is prime.

The programs for A090513, there is no canonical definition to state claims against.
-/

/-! ## A090513.P9784626388669352939

`A316428(xor(1, A029957(2*n+3)))`
-/

namespace A090513.P9784626388669352939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316428 (Int.xor 1 (A029957 (2 * n + 3))).toNat

end

end A090513.P9784626388669352939

/-! ## A090513.P17409723434421424224

`A099375(A238515(n+1)-A032766(n))`
-/

namespace A090513.P17409723434421424224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (A238515 (n + 1) - A032766 n).toNat

end

end A090513.P17409723434421424224

/-! ## A090513.P3183493041607348545

`A194441(A007502(n+1))+A069346(n+1)`
-/

namespace A090513.P3183493041607348545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194441 (A007502 (n + 1)).toNat + A069346 (n + 1)

end

end A090513.P3183493041607348545

/-!
# A090516: Perfect powers (at least a square) in which neighboring digits are distinct.

The programs for A090516, there is no canonical definition to state claims against.
-/

/-! ## A090516.P9273061230205506308

`∩[A001597(n+1), A043096(n+1)]`
-/

namespace A090516.P9273061230205506308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090516.P9273061230205506308

/-! ## A090516.P12435516044250815930

`record[A321802(∑[A076412(n)])]`
-/

namespace A090516.P12435516044250815930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090516.P12435516044250815930

/-! ## A090516.P684892125627968686

`record[A321802(A001597(n+1))]`
-/

namespace A090516.P684892125627968686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (A001597 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090516.P684892125627968686

/-! ## A090516.P10501344295770334122

`record[A321802(gcd(n, A301573(n)))]`
-/

namespace A090516.P10501344295770334122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (Int.gcd (n : ℤ) (A301573 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090516.P10501344295770334122

/-! ## A090516.P7237447096231672734

`filter[A001597(n+1), A196368(#)]`
-/

namespace A090516.P7237447096231672734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A196368 (f1 j).toNat = 1) n)

end

end A090516.P7237447096231672734

/-! ## A090516.P6008180834620523841

`filter[A043096(n+2), A075802(#)]`
-/

namespace A090516.P6008180834620523841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A090516.P6008180834620523841

/-! ## A090516.P13961053082100058935

`eq[A301573(n)+1, A196368(n)]`
-/

namespace A090516.P13961053082100058935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301573 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196368 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A090516.P13961053082100058935

/-! ## A090516.P218717251638190284

`record[A321802(abs(A157985(n+1)))]`
-/

namespace A090516.P218717251638190284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 |A157985 (n + 1)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090516.P218717251638190284

/-! ## A090516.P726046137107900575

`record[A351868(abs(A157985(n+1)))]`
-/

namespace A090516.P726046137107900575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351868 |A157985 (n + 1)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090516.P726046137107900575

/-! ## A090516.P3741687257353631495

`record[A321802(sqrt(A340588(n+1)))]`
-/

namespace A090516.P3741687257353631495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (SequenceMachineLib.roundAway (Real.sqrt (A340588 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090516.P3741687257353631495

/-!
# A090522: Largest prime of the form floor(n!/k). Primes arising in A090521.

The programs for A090522, there is no canonical definition to state claims against.
-/

/-! ## A090522.P1618174167418514450

`floor((n+2)!/A090521(n+2))`
-/

namespace A090522.P1618174167418514450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.factorial (n + 2) : ℚ) / (A090521 (n + 2) : ℚ)⌋

end

end A090522.P1618174167418514450

/-! ## A090522.P6446834387926496399

`A331959((n+2)!)`
-/

namespace A090522.P6446834387926496399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331959 (Nat.factorial (n + 2))

end

end A090522.P6446834387926496399

/-!
# A090524: Primes arising in A090523, or 0 if no such prime exists.

The programs for A090524, there is no canonical definition to state claims against.
-/

/-! ## A090524.P10403389577478319295

`floor((n+3)!/A090523(n+3))`
-/

namespace A090524.P10403389577478319295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.factorial (n + 3) : ℚ) / (A090523 (n + 3) : ℚ)⌋

end

end A090524.P10403389577478319295

/-!
# A090526: Primes arising in A090525, or 0 if A090525(n) = 0.

The programs for A090526, there is no canonical definition to state claims against.
-/

/-! ## A090526.P341715041579481940

`floor((n+2)^(n+2)/A090525(n+2))`
-/

namespace A090526.P341715041579481940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 2) ^ (n + 2) : ℚ) / (A090525 (n + 2) : ℚ)⌋

end

end A090526.P341715041579481940

/-!
# A090527: Smallest prime p such that floor((n^n)/p) is prime, or 0 if no such number exists.

The programs for A090527, there is no canonical definition to state claims against.
-/

/-! ## A090527.P1342364548925755983

`A006530(round(A302553(n+1)/A090528(n+1)))`
-/

namespace A090527.P1342364548925755983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway ((A302553 (n + 1) : ℚ) / (A090528 (n + 1) : ℚ))).toNat

end

end A090527.P1342364548925755983

/-! ## A090527.P675541712647715393

`A020639(round(A302553(n+1)/A090528(n+1)))`
-/

namespace A090527.P675541712647715393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.roundAway ((A302553 (n + 1) : ℚ) / (A090528 (n + 1) : ℚ))).toNat

end

end A090527.P675541712647715393

/-!
# A090529: a(n) is the smallest positive m such that n <= m!.

The programs for A090529, the canonical program `A090529.P4680555822996673914` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090529 has offset 0).

The definition of A090529 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A090529.P12593729858726785994

`fp[n!-acot(-n)]`
-/

namespace A090529.P12593729858726785994
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℝ) - SequenceMachineLib.acot (-(n : ℤ) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A090529.P12593729858726785994

namespace A090529

/-- `fp[n!-acot(-n)]` -/
def P12593729858726785994.Spec : Prop :=
  ∀ n, (P12593729858726785994.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P7962163017391464438

`∑[char[1+n!]]+1`
-/

namespace A090529.P7962163017391464438
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.factorial n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A090529.P7962163017391464438

namespace A090529

/-- `∑[char[1+n!]]+1` -/
def P7962163017391464438.Spec : Prop :=
  ∀ n, (P7962163017391464438.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P618647610943660028

`fp[(n+1)!+1]+1`
-/

namespace A090529.P618647610943660028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1

end

end A090529.P618647610943660028

namespace A090529

/-- `fp[(n+1)!+1]+1` -/
def P618647610943660028.Spec : Prop :=
  ∀ n, (P618647610943660028.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P2474933021488943722

`∑[char[∏[1+n]+1]]+1`
-/

namespace A090529.P2474933021488943722
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f3 j + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A090529.P2474933021488943722

namespace A090529

/-- `∑[char[∏[1+n]+1]]+1` -/
def P2474933021488943722.Spec : Prop :=
  ∀ n, (P2474933021488943722.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P11614463377401741612

`∑[char[abs(xor(n!, (-1)^n))]]`
-/

namespace A090529.P11614463377401741612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (Nat.factorial n : ℤ) ((-1) ^ n)|

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090529.P11614463377401741612

namespace A090529

/-- `∑[char[abs(xor(n!, (-1)^n))]]` -/
def P11614463377401741612.Spec : Prop :=
  ∀ n, (P11614463377401741612.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P12538872680807650283

`∑[char[abs(n-n*a(n-1))+1]]` with `a(0)=0`
-/

namespace A090529.P12538872680807650283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  |(n : ℤ) - (n : ℤ) * f2 (n - 1)| + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090529.P12538872680807650283

namespace A090529

/-- `∑[char[abs(n-n*a(n-1))+1]]` -/
def P12538872680807650283.Spec : Prop :=
  ∀ n, (P12538872680807650283.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P4680555822996673914

`∑[A316341(abs(1-n))]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A090529

/-- `∑[A316341(abs(1-n))]` -/
def P4680555822996673914.Spec : Prop :=
  ∀ n, P4680555822996673914.a n = A090529 n

theorem P4680555822996673914.correct : P4680555822996673914.Spec := by
  intro n
  simp only [A090529]

end A090529

/-! ## A090529.P11323059325703880681

`A028310(∑[char[A185387(n)]])`
-/

namespace A090529.P11323059325703880681
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185387 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A090529.P11323059325703880681

namespace A090529

/-- `A028310(∑[char[A185387(n)]])` -/
def P11323059325703880681.Spec : Prop :=
  ∀ n, P11323059325703880681.a n = A090529 n

end A090529

/-! ## A090529.P11866799650539173702

`A033307(∑[char[A166350(n+1)+1]])`
-/

namespace A090529.P11866799650539173702
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166350 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033307 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A090529.P11866799650539173702

namespace A090529

/-- `A033307(∑[char[A166350(n+1)+1]])` -/
def P11866799650539173702.Spec : Prop :=
  ∀ n, P11866799650539173702.a n = A090529 n

end A090529

/-! ## A090529.P1679121053713748459

`∑[char[Δ[A358694(n)]+1]]`
-/

namespace A090529.P1679121053713748459
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358694 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090529.P1679121053713748459

namespace A090529

/-- `∑[char[Δ[A358694(n)]+1]]` -/
def P1679121053713748459.Spec : Prop :=
  ∀ n, (P1679121053713748459.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P12502846822859738411

`runs[A220658(abs(1-n))]`
-/

namespace A090529.P12502846822859738411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220658 |1 - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A090529.P12502846822859738411

namespace A090529

/-- `runs[A220658(abs(1-n))]` -/
def P12502846822859738411.Spec : Prop :=
  ∀ n, (P12502846822859738411.a n : ℤ) = A090529 n

end A090529

/-! ## A090529.P1054296178102712229

`A084526(A084500(A005041(n²)))`
-/

namespace A090529.P1054296178102712229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084526 (A084500 (A005041 (n ^ 2)).toNat).toNat

end

end A090529.P1054296178102712229

namespace A090529

/-- `A084526(A084500(A005041(n²)))` -/
def P1054296178102712229.Spec : Prop :=
  ∀ n, P1054296178102712229.a n = A090529 n

end A090529

/-! ## A090529.P15509040660685876619

`A072649(A130312(A095791(n²+n)))`
-/

namespace A090529.P15509040660685876619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072649 (A130312 (A095791 (n ^ 2 + n)).toNat).toNat

end

end A090529.P15509040660685876619

namespace A090529

/-- `A072649(A130312(A095791(n²+n)))` -/
def P15509040660685876619.Spec : Prop :=
  ∀ n, P15509040660685876619.a n = A090529 n

end A090529

/-!
# A090530: Least multiple k of prime(n) such that (k-1,k+1) forms a twin prime pair, or 0 if no such number exists.

The programs for A090530, there is no canonical definition to state claims against.
-/

/-! ## A090530.P13307807331253426754

`A000040(n+1)*A071407(n+1)`
-/

namespace A090530.P13307807331253426754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A071407 (n + 1)

end

end A090530.P13307807331253426754

/-! ## A090530.P13799435715952849245

`lcm(A071407(n+1), A100484(n+1))`
-/

namespace A090530.P13799435715952849245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A071407 (n + 1)) (A100484 (n + 1))

end

end A090530.P13799435715952849245

/-! ## A090530.P18420980292657261773

`A005117(A071403(n+1))*A071407(n+1)`
-/

namespace A090530.P18420980292657261773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A071403 (n + 1)).toNat * A071407 (n + 1)

end

end A090530.P18420980292657261773

/-! ## A090530.P5277692157578793410

`A067747(2*n+1)*A071407(n+1)`
-/

namespace A090530.P5277692157578793410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (2 * n + 1) * A071407 (n + 1)

end

end A090530.P5277692157578793410

/-! ## A090530.P17252643810384605291

`A071256(Δ[A007504(n)])`
-/

namespace A090530.P17252643810384605291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071256 (f1 (n + 1) - f1 n).toNat

end

end A090530.P17252643810384605291

/-! ## A090530.P1234773623624280244

`A100484(n+1)*A124522(A000040(n+1))`
-/

namespace A090530.P1234773623624280244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) * A124522 (A000040 (n + 1)).toNat

end

end A090530.P1234773623624280244

/-!
# A090531: Least multiple of n! sandwiched between twin primes, or 0 if no such number exists.

The programs for A090531, there is no canonical definition to state claims against.
-/

/-! ## A090531.P7086874407534135451

`A071256(A000142(n+1))`
-/

namespace A090531.P7086874407534135451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071256 (A000142 (n + 1)).toNat

end

end A090531.P7086874407534135451

/-! ## A090531.P6943311526314701652

`(n+1)!*A071406(n+1)`
-/

namespace A090531.P6943311526314701652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A071406 (n + 1)

end

end A090531.P6943311526314701652

/-! ## A090531.P8405565516576992372

`record[A098361(n)]*A071406(n+1)`
-/

namespace A090531.P8405565516576992372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A071406 (n + 1)

end

end A090531.P8405565516576992372

/-! ## A090531.P2303687050920655922

`A000142(n+1)*A071406(n+1)`
-/

namespace A090531.P2303687050920655922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A071406 (n + 1)

end

end A090531.P2303687050920655922

/-! ## A090531.P3594118819405102148

`Δ[A003422(n+1)]*A071406(n+1)`
-/

namespace A090531.P3594118819405102148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A071406 (n + 1)

end

end A090531.P3594118819405102148

/-!
# A090532: Let f(n) = n - pi(n) = A062298(n). Then a(n) = least number of steps such that f(f(...(n))) = 1.

The programs for A090532, the canonical program `A090532.P8644963621177349986` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090532 has offset 1).

The definition of A090532 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A090532.P15912370187395073427

`fp[∑[A338237(n)]]`
-/

namespace A090532.P15912370187395073427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338237 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A090532.P15912370187395073427

namespace A090532

/-- `fp[∑[A338237(n)]]` -/
def P15912370187395073427.Spec : Prop :=
  ∀ n, (P15912370187395073427.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P15683652868612900360

`fp[A025003(n+1)-1]`
-/

namespace A090532.P15683652868612900360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025003 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A090532.P15683652868612900360

namespace A090532

/-- `fp[A025003(n+1)-1]` -/
def P15683652868612900360.Spec : Prop :=
  ∀ n, (P15683652868612900360.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P8644963621177349986

`fp[A072668(a(n-1))]` with `a(0)=1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A090532

/-- `fp[A072668(a(n-1))]` -/
def P8644963621177349986.Spec : Prop :=
  ∀ n, (P8644963621177349986.a n : ℤ) = A090532 (n + 1)

theorem P8644963621177349986.correct : P8644963621177349986.Spec := by
  intro n
  simp only [A090532, Nat.add_sub_cancel]

end A090532

/-! ## A090532.P6242793335485490239

`1+a(A065855(n+1))` with `a(0)=0`
-/

namespace A090532.P6242793335485490239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A065855 (n + 1)).toNat

end

end A090532.P6242793335485490239

namespace A090532

/-- `1+a(A065855(n+1))` -/
def P6242793335485490239.Spec : Prop :=
  ∀ n, (P6242793335485490239.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P14763570981309600231

`1+a(∑[A066247(n+1)])` with `a(0)=0`
-/

namespace A090532.P14763570981309600231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A090532.P14763570981309600231

namespace A090532

/-- `1+a(∑[A066247(n+1)])` -/
def P14763570981309600231.Spec : Prop :=
  ∀ n, (P14763570981309600231.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P403966915225174198

`∑[abs(a(A066246(n+1)))]` with `a(0)=0, a(1)=1`
-/

namespace A090532.P403966915225174198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (A066246 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090532.P403966915225174198

namespace A090532

/-- `∑[abs(a(A066246(n+1)))]` -/
def P403966915225174198.Spec : Prop :=
  ∀ n, (P403966915225174198.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P10580999711288142657

`1+a(A062298(1+n)-1)` with `a(0)=0`
-/

namespace A090532.P10580999711288142657
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A062298 (1 + n) - 1).toNat

end

end A090532.P10580999711288142657

namespace A090532

/-- `1+a(A062298(1+n)-1)` -/
def P10580999711288142657.Spec : Prop :=
  ∀ n, (P10580999711288142657.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P4402858245316699999

`1+a(n-A000720(n+1))` with `a(0)=0`
-/

namespace A090532.P4402858245316699999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a ((n : ℤ) - A000720 (n + 1)).toNat

end

end A090532.P4402858245316699999

namespace A090532

/-- `1+a(n-A000720(n+1))` -/
def P4402858245316699999.Spec : Prop :=
  ∀ n, (P4402858245316699999.a n : ℤ) = A090532 (n + 1)

end A090532

/-! ## A090532.P7629484801283414418

`floor(log(A344297(n+1)))`
-/

namespace A090532.P7629484801283414418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A344297 (n + 1) : ℝ)⌋

end

end A090532.P7629484801283414418

namespace A090532

/-- `floor(log(A344297(n+1)))` -/
def P7629484801283414418.Spec : Prop :=
  ∀ n, P7629484801283414418.a n = A090532 (n + 1)

end A090532

/-! ## A090532.P5180051984716993351

`A000195(A344297(n+1))`
-/

namespace A090532.P5180051984716993351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (A344297 (n + 1)).toNat

end

end A090532.P5180051984716993351

namespace A090532

/-- `A000195(A344297(n+1))` -/
def P5180051984716993351.Spec : Prop :=
  ∀ n, P5180051984716993351.a n = A090532 (n + 1)

end A090532

/-!
# A090534: Least n-digit prime in which every two-digit string is also a prime, or 0 if no such number exists. (n-1 two-digit string primes occur.)

The programs for A090534, there is no canonical definition to state claims against.
-/

/-! ## A090534.P676972049179102393

`∑{d}[A384873(n+1), #]-1`
-/

namespace A090534.P676972049179102393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - 1

end

end A090534.P676972049179102393

/-! ## A090534.P4435176721287385787

`A384873(A038106(n+1)+1)`
-/

namespace A090534.P4435176721287385787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384873 (A038106 (n + 1) + 1).toNat

end

end A090534.P4435176721287385787

/-!
# A090535: Least n-digit prime using digit 7 once and rest all 1, or 0 if no such prime exists.

The programs for A090535, there is no canonical definition to state claims against.
-/

/-! ## A090535.P10404122044238123686

`A092509(A165246(n+1))`
-/

namespace A090535.P10404122044238123686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092509 (A165246 (n + 1)).toNat

end

end A090535.P10404122044238123686

/-!
# A090537: Least n-digit prime using digit 3 once and rest all 1, or 0 if no such prime exists.

The programs for A090537, there is no canonical definition to state claims against.
-/

/-! ## A090537.P10334347919453032119

`A092509(∑[10^n]+2)`
-/

namespace A090537.P10334347919453032119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092509 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A090537.P10334347919453032119

/-!
# A090538: Location of 3 in A090537, or 0 if A090537 is 0.

The programs for A090538, there is no canonical definition to state claims against.
-/

/-! ## A090538.P13278617206583486104

`val(A007401(A070939(3*n)+A068059(3*n+4)), 2)`
-/

namespace A090538.P13278617206583486104
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A007401 (A070939 (3 * n) + A068059 (3 * n + 4)).toNat).toNat 2

end

end A090538.P13278617206583486104

/-!
# A090539: Total number of parts equal to 1 in all plane partitions of n.

The programs for A090539, there is no canonical definition to state claims against.
-/

/-! ## A090539.P3718512071007350835

`A092288(A152947(n+1))-floor(acot(n))`
-/

namespace A090539.P3718512071007350835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092288 (A152947 (n + 1)).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A090539.P3718512071007350835

/-! ## A090539.P18357614231619771718

`A092288(A152947(1+n))-A000007(n)`
-/

namespace A090539.P18357614231619771718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092288 (A152947 (1 + n)).toNat - A000007 n

end

end A090539.P18357614231619771718

/-! ## A090539.P12975766784531713143

`A057427(n)*A092288(A152947(n+1))`
-/

namespace A090539.P12975766784531713143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A092288 (A152947 (n + 1)).toNat

end

end A090539.P12975766784531713143

/-! ## A090539.P1377568761956730153

`A092288(A152947(n+1))%A008921(n)`
-/

namespace A090539.P1377568761956730153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092288 (A152947 (n + 1)).toNat) (A008921 n)

end

end A090539.P1377568761956730153

/-! ## A090539.P15037167441916641597

`A002828(n²)*A092288(A152947(n+1))`
-/

namespace A090539.P15037167441916641597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (n ^ 2) * A092288 (A152947 (n + 1)).toNat

end

end A090539.P15037167441916641597

/-! ## A090539.P4957034704909262231

`A092288(A152947(n+1))-(2-A000122(n²))`
-/

namespace A090539.P4957034704909262231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092288 (A152947 (n + 1)).toNat - (2 - A000122 (n ^ 2))

end

end A090539.P4957034704909262231

/-! ## A090539.P2675588964926365265

`A092288(A152947(n+1))-A000122(∑[2*n])`
-/

namespace A090539.P2675588964926365265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092288 (A152947 (n + 1)).toNat - A000122 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A090539.P2675588964926365265

/-! ## A090539.P9120267904939853716

`A000040(n+1)%2*A092288(A152947(n+1))`
-/

namespace A090539.P9120267904939853716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A092288 (A152947 (n + 1)).toNat

end

end A090539.P9120267904939853716

/-! ## A090539.P9927685730364876568

`A092288(A152947(n+1))-and(1, A000010(n+2))`
-/

namespace A090539.P9927685730364876568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092288 (A152947 (n + 1)).toNat - Int.land 1 (A000010 (n + 2))

end

end A090539.P9927685730364876568

/-! ## A090539.P14855008561257197349

`A092288(A152947(n+1))-A000045(C(2, n+2))`
-/

namespace A090539.P14855008561257197349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092288 (A152947 (n + 1)).toNat - A000045 (Nat.choose 2 (n + 2))

end

end A090539.P14855008561257197349

/-!
# A090541: a(n) = floor((Sum_{r=1..n} r)*(Sum_{r=1..n} 1/r)).

The programs for A090541, the canonical program `A090541.P13750845077177101517` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090541 has offset 1).

The definition of A090541 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1949 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A090541.P13750845077177101517

`floor(∑[1/(n+1)]*∑[n+1])`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090541

/-- `floor(∑[1/(n+1)]*∑[n+1])` -/
def P13750845077177101517.Spec : Prop :=
  ∀ n, P13750845077177101517.a n = A090541 (n + 1)

theorem P13750845077177101517.correct : P13750845077177101517.Spec := by
  intro n
  simp only [A090541, Nat.add_sub_cancel]

end A090541

/-! ## A090541.P10178757706814150059

`∑[∑[A220517(or(1, n*(n+2)))]]`
-/

namespace A090541.P10178757706814150059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220517 (Nat.lor 1 (n * (n + 2)))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090541.P10178757706814150059

namespace A090541

/-- `∑[∑[A220517(or(1, n*(n+2)))]]` -/
def P10178757706814150059.Spec : Prop :=
  ∀ n, P10178757706814150059.a n = A090541 (n + 1)

end A090541

/-! ## A090541.P9289816614385556870

`∑[∑[A060501(A175165(n))]]`
-/

namespace A090541.P9289816614385556870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060501 (A175165 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090541.P9289816614385556870

namespace A090541

/-- `∑[∑[A060501(A175165(n))]]` -/
def P9289816614385556870.Spec : Prop :=
  ∀ n, P9289816614385556870.a n = A090541 (n + 1)

end A090541

/-! ## A090541.P2516685249063888594

`∑[∑[A194550(A085046(n+1))]]`
-/

namespace A090541.P2516685249063888594
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194550 (A085046 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090541.P2516685249063888594

namespace A090541

/-- `∑[∑[A194550(A085046(n+1))]]` -/
def P2516685249063888594.Spec : Prop :=
  ∀ n, P2516685249063888594.a n = A090541 (n + 1)

end A090541

/-! ## A090541.P15282438818490441429

`∑[A291883(n)+A055570(3*n)]`
-/

namespace A090541.P15282438818490441429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291883 n + A055570 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090541.P15282438818490441429

namespace A090541

/-- `∑[A291883(n)+A055570(3*n)]` -/
def P15282438818490441429.Spec : Prop :=
  ∀ n, P15282438818490441429.a n = A090541 (n + 1)

end A090541

/-!
# A090543: a(1) = 3, then a(n) = least prime, not already present, beginning with the digit reversal of a(n-1).

The programs for A090543, there is no canonical definition to state claims against.
-/

/-! ## A090543.P8527800483364212930

`p?[A034050(A175840(n))]`
-/

namespace A090543.P8527800483364212930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (A175840 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A090543.P8527800483364212930

/-!
# A090544: Let f(k) = k + pi(k); a(n) = least number of steps for f(f(f(...(n)))) to reach a prime.

The programs for A090544, there is no canonical definition to state claims against.
-/

/-! ## A090544.P1274130924945724612

`A276010(A276010(n))+A265333(A048578(n))`
-/

namespace A090544.P1274130924945724612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276010 (A276010 n).toNat + A265333 (A048578 n).toNat

end

end A090544.P1274130924945724612

/-!
# A090546: Position of first occurrence of n in A090544.

The programs for A090546, there is no canonical definition to state claims against.
-/

/-! ## A090546.P2394991738652203186

`fo[A090544(n+2)-1]+2`
-/

namespace A090546.P2394991738652203186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090544 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A090546.P2394991738652203186

/-!
# A090547: Leading entries in triangle in A090548 and A113470.

The programs for A090547, there is no canonical definition to state claims against.
-/

/-! ## A090547.P14998372957540259567

`A113470(∑[n]+1)`
-/

namespace A090547.P14998372957540259567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113470 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A090547.P14998372957540259567

/-! ## A090547.P14372503455559648649

`A087308(n+1)%A041384(n)`
-/

namespace A090547.P14372503455559648649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087308 (n + 1)) (A041384 n)

end

end A090547.P14372503455559648649

/-! ## A090547.P2583599740209850416

`A090548(n+1)-A090549(n+1)*n`
-/

namespace A090547.P2583599740209850416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090548 (n + 1) - A090549 (n + 1) * (n : ℤ)

end

end A090547.P2583599740209850416

/-! ## A090547.P12436637873679881936

`A087308(A000027(n+1))%A322417(n)`
-/

namespace A090547.P12436637873679881936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087308 (A000027 (n + 1)).toNat) (A322417 n)

end

end A090547.P12436637873679881936

/-!
# A090548: Least number that ends an arithmetic progression of n numbers with the same number of divisors.

The programs for A090548, there is no canonical definition to state claims against.
-/

/-! ## A090548.P12911064472903655312

`A090547(n+1)+n*A090549(n+1)`
-/

namespace A090548.P12911064472903655312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090547 (n + 1) + (n : ℤ) * A090549 (n + 1)

end

end A090548.P12911064472903655312

/-! ## A090548.P7656078579685398687

`A113470(∑[1+n])`
-/

namespace A090548.P7656078579685398687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113470 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A090548.P7656078579685398687

/-! ## A090548.P14575371954850188824

`record[A113470(A133825(n))]`
-/

namespace A090548.P14575371954850188824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113470 (A133825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090548.P14575371954850188824

/-! ## A090548.P16993749226013518225

`record[A113470(abs(A122432(n)))]`
-/

namespace A090548.P16993749226013518225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113470 |A122432 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090548.P16993749226013518225

/-! ## A090548.P15148158830312277878

`record[A023531(n)*A113470(n+1)]`
-/

namespace A090548.P15148158830312277878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A113470 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090548.P15148158830312277878

/-!
# A090549: Common difference of arithmetic progression in n-th row of A090548 and A113470.

The programs for A090549, there is no canonical definition to state claims against.
-/

/-! ## A090549.P12402298209922081242

`A034386(n)%A003963(A252167(n+1))`
-/

namespace A090549.P12402298209922081242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034386 n) (A003963 (A252167 (n + 1)).toNat)

end

end A090549.P12402298209922081242

/-! ## A090549.P2539931205083525776

`A081375(A006530(n!))`
-/

namespace A090549.P2539931205083525776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081375 (A006530 (Nat.factorial n)).toNat

end

end A090549.P2539931205083525776

/-! ## A090549.P11267257707147100847

`A034386(n)%A053319(A000302(n))`
-/

namespace A090549.P11267257707147100847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034386 n) (A053319 (A000302 n).toNat)

end

end A090549.P11267257707147100847

/-!
# A090550: Decimal expansion of solution to n/x = x - n for n = 5.

The programs for A090550, there is no canonical definition to state claims against.
-/

/-! ## A090550.P10696593829295974598

`A134973(floor(acot(n)²+n))`
-/

namespace A090550.P10696593829295974598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134973 (⌊SequenceMachineLib.acot (n : ℝ) ^ 2 + (n : ℝ)⌋.toNat + 1)

end

end A090550.P10696593829295974598

/-! ## A090550.P12839028264800999998

`A001622(n)+A374883(n)-A104457(n)`
-/

namespace A090550.P12839028264800999998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001622 (n + 1) + (A374883 (n + 1) - A104457 (n + 1))

end

end A090550.P12839028264800999998

/-! ## A090550.P7381163131317666008

`A003462(n)+A374883(n)-A261547(n)`
-/

namespace A090550.P7381163131317666008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + (A374883 (n + 1) - A261547 n)

end

end A090550.P7381163131317666008

/-!
# A090552: a(1)=1; for n>1, a(n) is the smallest positive integer for which sigma(a(n)) is a multiple of sigma(a(n-1)).

The programs for A090552, there is no canonical definition to state claims against.
-/

/-! ## A090552.P18340117480857822138

`A069789(a(n-1))` with `a(0)=1`
-/

namespace A090552.P18340117480857822138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A069789 (a (n - 1)).toNat

end

end A090552.P18340117480857822138

/-! ## A090552.P10757657069183281875

`A282255(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A090552.P10757657069183281875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A282255 (a (n - 1)).toNat + a (n - 1)

end

end A090552.P10757657069183281875

/-!
# A090553: Sigma(A090552(n)).

The programs for A090553, there is no canonical definition to state claims against.
-/

/-! ## A090553.P2878316281306354103

`A000203(A090552(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A090553.P2878316281306354103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A090552 (n + 1)).toNat

end

end A090553.P2878316281306354103

/-! ## A090553.P8972357048405210778

`∑{d}[A090552(1+n), #]`
-/

namespace A090553.P8972357048405210778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090552 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A090553.P8972357048405210778

/-! ## A090553.P17988741512457660558

`∏{p}[A090552(n+1), 1+#]`
-/

namespace A090553.P17988741512457660558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090552 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 + p)

end

end A090553.P17988741512457660558

/-! ## A090553.P10551139294570073929

`∑{d}[A069789(a(n-1)), #]` with `a(0)=1`
-/

namespace A090553.P10551139294570073929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A069789 (f1 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A090553.P10551139294570073929

/-! ## A090553.P14154853299991381692

`∑{d}[A282255(a(n-1))+a(n-1), #]` with `a(0)=1`
-/

namespace A090553.P14154853299991381692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A282255 (f1 (n - 1)).toNat + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A090553.P14154853299991381692

/-! ## A090553.P7546348402189552380

`A000113(A090552(n+1))`
-/

namespace A090553.P7546348402189552380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000113 (A090552 (n + 1)).toNat

end

end A090553.P7546348402189552380

/-!
# A090556: Beginning with 1, a(n) = least number m > a(n-1) such that phi(a(n-1)) divides phi(m).

The programs for A090556, there is no canonical definition to state claims against.
-/

/-! ## A090556.P14686270733121964186

`A069797(a(n-1))` with `a(0)=1`
-/

namespace A090556.P14686270733121964186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A069797 (a (n - 1)).toNat

end

end A090556.P14686270733121964186

/-! ## A090556.P9791165592401716754

`A282016(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A090556.P9791165592401716754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A282016 (a (n - 1)).toNat + a (n - 1)

end

end A090556.P9791165592401716754

/-! ## A090556.P8060256550081403508

`record[A069797(a(A064989(n)))]` with `a(0)=1, a(1)=1`
-/

namespace A090556.P8060256550081403508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A069797 (f1 (A064989 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090556.P8060256550081403508

/-!
# A090557: a(n) = phi(A090556(n)).

The programs for A090557, there is no canonical definition to state claims against.
-/

/-! ## A090557.P3171398563239155788

`A000010(A090556(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A090557.P3171398563239155788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A090556 (n + 1)).toNat

end

end A090557.P3171398563239155788

/-! ## A090557.P12875574025182013259

`A225530(A090556(n+1)+A000007(n))`
-/

namespace A090557.P12875574025182013259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225530 (A090556 (n + 1) + A000007 n).toNat

end

end A090557.P12875574025182013259

/-! ## A090557.P9805909825789791563

`A225530(lcm(2, A090556(n+1)))`
-/

namespace A090557.P9805909825789791563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225530 (Int.lcm 2 (A090556 (n + 1)))

end

end A090557.P9805909825789791563

/-!
# A090559: Beginning with 2, least number such that concatenation of r copies of a(r), r = 1 to n is prime.

The programs for A090559, there is no canonical definition to state claims against.
-/

/-! ## A090559.P7607343680125591773

`gcd(A053387(n+1), A113581(A074664(n+1)))`
-/

namespace A090559.P7607343680125591773
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053387 (n + 1)) (A113581 (A074664 (n + 1)).toNat)

end

end A090559.P7607343680125591773

/-! ## A090559.P4162089007219182105

`A020137(n+5)%A065190(A084955(n+1))`
-/

namespace A090559.P4162089007219182105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020137 (n + 5)) (A065190 (A084955 (n + 1)).toNat)

end

end A090559.P4162089007219182105

/-!
# A090561: Least n-th power that begins with k^(n-1) for some k > 1.

The programs for A090561, there is no canonical definition to state claims against.
-/

/-! ## A090561.P12912541598918277480

`A090568(n+1)^(n+1)`
-/

namespace A090561.P12912541598918277480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090568 (n + 1) ^ (n + 1)

end

end A090561.P12912541598918277480

/-! ## A090561.P18390040579910874187

`root(A090568(n+1), 2/A103517(n))`
-/

namespace A090561.P18390040579910874187
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A090568 (n + 1) : ℝ) ^ (1 / (2 / (A103517 n : ℚ) : ℝ))

end

end A090561.P18390040579910874187

/-! ## A090561.P11293377918922088393

`root(A090568(n+1), 1/A000027(n+1))`
-/

namespace A090561.P11293377918922088393
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A090568 (n + 1) : ℝ) ^ (1 / (1 / (A000027 (n + 1) : ℚ) : ℝ))

end

end A090561.P11293377918922088393

/-!
# A090562: Primes of the form 5k^2 + 5k + 1.

The programs for A090562, the canonical program `A090562.P6176519161748615572` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090562 has offset 1).

The definition of A090562 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2468 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A090562.P6176519161748615572

`A062786(A090563(1+n)+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A090562

/-- `A062786(A090563(1+n)+1)` -/
def P6176519161748615572.Spec : Prop :=
  ∀ n, P6176519161748615572.a n = A090562 (n + 1)

theorem P6176519161748615572.correct : P6176519161748615572.Spec := by
  intro n
  simp only [A090562, Nat.add_sub_cancel]

end A090562

/-! ## A090562.P12905414753257138888

`1+A124080(A090563(n+1))`
-/

namespace A090562.P12905414753257138888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A124080 (A090563 (n + 1)).toNat

end

end A090562.P12905414753257138888

namespace A090562

/-- `1+A124080(A090563(n+1))` -/
def P12905414753257138888.Spec : Prop :=
  ∀ n, P12905414753257138888.a n = A090562 (n + 1)

end A090562

/-! ## A090562.P15921139377111375921

`record[A125239(1+n)]`
-/

namespace A090562.P15921139377111375921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090562.P15921139377111375921

namespace A090562

/-- `record[A125239(1+n)]` -/
def P15921139377111375921.Spec : Prop :=
  ∀ n, P15921139377111375921.a n = A090562 (n + 1)

end A090562

/-! ## A090562.P3037050021803818753

`A125239(A090563(n+1))`
-/

namespace A090562.P3037050021803818753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (A090563 (n + 1)).toNat

end

end A090562.P3037050021803818753

namespace A090562

/-- `A125239(A090563(n+1))` -/
def P3037050021803818753.Spec : Prop :=
  ∀ n, P3037050021803818753.a n = A090562 (n + 1)

end A090562

/-! ## A090562.P12094681796897689759

`record[A125239(A028310(n))%A016898(n)]`
-/

namespace A090562.P12094681796897689759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125239 (A028310 n).toNat) (A016898 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090562.P12094681796897689759

namespace A090562

/-- `record[A125239(A028310(n))%A016898(n)]` -/
def P12094681796897689759.Spec : Prop :=
  ∀ n, P12094681796897689759.a n = A090562 (n + 1)

end A090562

/-! ## A090562.P8350007137688692034

`∩[A030430(n+1), A032527(n)]`
-/

namespace A090562.P8350007137688692034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P8350007137688692034

namespace A090562

/-- `∩[A030430(n+1), A032527(n)]` -/
def P8350007137688692034.Spec : Prop :=
  ∀ n, (P8350007137688692034.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P8829384014322140277

`∩[A030430(n+1), A239767(n)]`
-/

namespace A090562.P8829384014322140277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P8829384014322140277

namespace A090562

/-- `∩[A030430(n+1), A239767(n)]` -/
def P8829384014322140277.Spec : Prop :=
  ∀ n, (P8829384014322140277.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P8527004862376937299

`∩[A030430(n+1), A062786(n+1)]`
-/

namespace A090562.P8527004862376937299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P8527004862376937299

namespace A090562

/-- `∩[A030430(n+1), A062786(n+1)]` -/
def P8527004862376937299.Spec : Prop :=
  ∀ n, (P8527004862376937299.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P6789630123094926402

`p?[∑[10*n]+1]`
-/

namespace A090562.P6789630123094926402
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A090562.P6789630123094926402

namespace A090562

/-- `p?[∑[10*n]+1]` -/
def P6789630123094926402.Spec : Prop :=
  ∀ n, (P6789630123094926402.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P10228301020310760855

`abs(2-p?[(n-1)*5*n+1])+2`
-/

namespace A090562.P10228301020310760855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (5 * n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)| + 2

end

end A090562.P10228301020310760855

namespace A090562

/-- `abs(2-p?[(n-1)*5*n+1])+2` -/
def P10228301020310760855.Spec : Prop :=
  ∀ n, P10228301020310760855.a n = A090562 (n + 1)

end A090562

/-! ## A090562.P3990374687670412574

`record[p?[A032527(A052938(n))]]`
-/

namespace A090562.P3990374687670412574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 (A052938 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090562.P3990374687670412574

namespace A090562

/-- `record[p?[A032527(A052938(n))]]` -/
def P3990374687670412574.Spec : Prop :=
  ∀ n, P3990374687670412574.a n = A090562 (n + 1)

end A090562

/-! ## A090562.P4868424984030210561

`∩[A032527(n), A090756(n+1)]`
-/

namespace A090562.P4868424984030210561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P4868424984030210561

namespace A090562

/-- `∩[A032527(n), A090756(n+1)]` -/
def P4868424984030210561.Spec : Prop :=
  ∀ n, (P4868424984030210561.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P12947872224872763636

`∩[A045453(n+1), A239767(n)]`
-/

namespace A090562.P12947872224872763636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P12947872224872763636

namespace A090562

/-- `∩[A045453(n+1), A239767(n)]` -/
def P12947872224872763636.Spec : Prop :=
  ∀ n, (P12947872224872763636.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P2771237755498385009

`∩[A090756(n+1), A239767(n)]`
-/

namespace A090562.P2771237755498385009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P2771237755498385009

namespace A090562

/-- `∩[A090756(n+1), A239767(n)]` -/
def P2771237755498385009.Spec : Prop :=
  ∀ n, (P2771237755498385009.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P3270382309160079821

`∩[A045453(n+1), A062786(n+1)]`
-/

namespace A090562.P3270382309160079821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P3270382309160079821

namespace A090562

/-- `∩[A045453(n+1), A062786(n+1)]` -/
def P3270382309160079821.Spec : Prop :=
  ∀ n, (P3270382309160079821.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P7281237658656446129

`∩[A062786(n+1), A090756(n+1)]`
-/

namespace A090562.P7281237658656446129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P7281237658656446129

namespace A090562

/-- `∩[A062786(n+1), A090756(n+1)]` -/
def P7281237658656446129.Spec : Prop :=
  ∀ n, (P7281237658656446129.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P2418729824033914543

`∩[A032527(n), A117048(n+1)]`
-/

namespace A090562.P2418729824033914543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P2418729824033914543

namespace A090562

/-- `∩[A032527(n), A117048(n+1)]` -/
def P2418729824033914543.Spec : Prop :=
  ∀ n, (P2418729824033914543.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P13204821573044642624

`∩[A032527(n), A117112(n+1)]`
-/

namespace A090562.P13204821573044642624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032527 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P13204821573044642624

namespace A090562

/-- `∩[A032527(n), A117112(n+1)]` -/
def P13204821573044642624.Spec : Prop :=
  ∀ n, (P13204821573044642624.a n : ℤ) = A090562 (n + 1)

end A090562

/-! ## A090562.P4491156305727753849

`∩[A117048(n+1), A239767(n)]`
-/

namespace A090562.P4491156305727753849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A090562.P4491156305727753849

namespace A090562

/-- `∩[A117048(n+1), A239767(n)]` -/
def P4491156305727753849.Spec : Prop :=
  ∀ n, (P4491156305727753849.a n : ℤ) = A090562 (n + 1)

end A090562

/-!
# A090563: Numbers k such that 5*k^2 + 5*k + 1 is prime.

The programs for A090563, the canonical program `A090563.P10804829428092419224` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090563 has offset 1).

The definition of A090563 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 622 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A090563.P10804829428092419224

`eq[6, A278247(A016861(n))]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A090563

/-- `eq[6, A278247(A016861(n))]` -/
def P10804829428092419224.Spec : Prop :=
  ∀ n, (P10804829428092419224.a n : ℤ) = A090563 (n + 1)

theorem P10804829428092419224.correct : P10804829428092419224.Spec := by
  intro n
  simp only [A090563, Nat.add_sub_cancel]

end A090563

/-! ## A090563.P7410302888540687665

`lt[n², A125239(n+1)]+1`
-/

namespace A090563.P7410302888540687665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A090563.P7410302888540687665

namespace A090563

/-- `lt[n², A125239(n+1)]+1` -/
def P7410302888540687665.Spec : Prop :=
  ∀ n, (P7410302888540687665.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P4329480893939980677

`eq[A062786(n+1), A125239(A028310(n))]`
-/

namespace A090563.P4329480893939980677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A090563.P4329480893939980677

namespace A090563

/-- `eq[A062786(n+1), A125239(A028310(n))]` -/
def P4329480893939980677.Spec : Prop :=
  ∀ n, (P4329480893939980677.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P3567303608546700695

`eq[2*A125239(A028310(n)), A273366(n)]`
-/

namespace A090563.P3567303608546700695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125239 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273366 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A090563.P3567303608546700695

namespace A090563

/-- `eq[2*A125239(A028310(n)), A273366(n)]` -/
def P3567303608546700695.Spec : Prop :=
  ∀ n, (P3567303608546700695.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P5945222895460515575

`eq[(A001545(n)+1)/5, A125239(A028310(n))]`
-/

namespace A090563.P5945222895460515575
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001545 n + 1 : ℚ) / 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A090563.P5945222895460515575

namespace A090563

/-- `eq[(A001545(n)+1)/5, A125239(A028310(n))]` -/
def P5945222895460515575.Spec : Prop :=
  ∀ n, (P5945222895460515575.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P8332052733722565973

`eq[(A069133(n+1)+1)/2, A125239(A028310(n))]`
-/

namespace A090563.P8332052733722565973
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069133 (n + 1) + 1 : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A090563.P8332052733722565973

namespace A090563

/-- `eq[(A069133(n+1)+1)/2, A125239(A028310(n))]` -/
def P8332052733722565973.Spec : Prop :=
  ∀ n, (P8332052733722565973.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P8489997167146659967

`eq[A005904(n)/(2*n+1), A125239(A028310(n))]`
-/

namespace A090563.P8489997167146659967
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005904 n : ℚ) / (2 * n + 1 : ℚ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125239 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A090563.P8489997167146659967

namespace A090563

/-- `eq[A005904(n)/(2*n+1), A125239(A028310(n))]` -/
def P8489997167146659967.Spec : Prop :=
  ∀ n, (P8489997167146659967.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P15291208195463045597

`eq[1, ∑{e}[∑[A008592(n)]+1, #]]`
-/

namespace A090563.P15291208195463045597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A090563.P15291208195463045597

namespace A090563

/-- `eq[1, ∑{e}[∑[A008592(n)]+1, #]]` -/
def P15291208195463045597.Spec : Prop :=
  ∀ n, (P15291208195463045597.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P6131649068003654739

`eq[1, A001222(∑[10*n]+1)]`
-/

namespace A090563.P6131649068003654739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∑ j ∈ Finset.range (n + 1), f3 j + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A090563.P6131649068003654739

namespace A090563

/-- `eq[1, A001222(∑[10*n]+1)]` -/
def P6131649068003654739.Spec : Prop :=
  ∀ n, (P6131649068003654739.a n : ℤ) = A090563 (n + 1)

end A090563

/-! ## A090563.P8543776580312748733

`eq[2, A000005(∑[10*n]+1)]`
-/

namespace A090563.P8543776580312748733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f3 j + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A090563.P8543776580312748733

namespace A090563

/-- `eq[2, A000005(∑[10*n]+1)]` -/
def P8543776580312748733.Spec : Prop :=
  ∀ n, (P8543776580312748733.a n : ℤ) = A090563 (n + 1)

end A090563

/-!
# A090566: a(1) = 1; thereafter a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A090566, there is no canonical definition to state claims against.
-/

/-! ## A090566.P4950126146473429408

`A243091(a(n-1))` with `a(0)=1`
-/

namespace A090566.P4950126146473429408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A090566.P4950126146473429408

/-! ## A090566.P18032829415786480536

`A243093(a(n-1))` with `a(0)=1`
-/

namespace A090566.P18032829415786480536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A243093 (a (n - 1)).toNat

end

end A090566.P18032829415786480536

/-!
# A090567: Squares arising in A082209.

The programs for A090567, there is no canonical definition to state claims against.
-/

/-! ## A090567.P1848423303427286399

`A082210(n+2)²`
-/

namespace A090567.P1848423303427286399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082210 (n + 2) ^ 2

end

end A090567.P1848423303427286399

/-!
# A090568: Least m such that m^n begins with k^(n-1) for some k > 1.

The programs for A090568, there is no canonical definition to state claims against.
-/

/-! ## A090568.P217882356479590243

`a(n-1)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=3, a(4)=7, a(5)=10`
-/

namespace A090568.P217882356479590243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 3, 7, 10] fun n a =>
  a (n - 1)

end

end A090568.P217882356479590243

/-!
# A090569: The survivor w(n,2) in a modified Josephus problem, with a step of 2.

The programs for A090569, the canonical program `A090569.P7796603014024756614` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090569 has offset 1).

The definition of A090569 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090569.P7796603014024756614

`A063695(n)+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A090569

/-- `A063695(n)+1` -/
def P7796603014024756614.Spec : Prop :=
  ∀ n, P7796603014024756614.a n = A090569 (n + 1)

theorem P7796603014024756614.correct : P7796603014024756614.Spec := by
  intro n
  simp only [A090569, Nat.add_sub_cancel]

end A090569

/-! ## A090569.P14099730183532415968

`1+and(∑[2*(T(n-1,k-1)+T(n-1,k))], n)` with `a(0)=2`
-/

namespace A090569.P14099730183532415968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  2 * (SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.land (∑ j ∈ Finset.range (n + 1), f1 j) n

end

end A090569.P14099730183532415968

namespace A090569

/-- `1+and(∑[2*(T(n-1,k-1)+T(n-1,k))], n)` -/
def P14099730183532415968.Spec : Prop :=
  ∀ n, (P14099730183532415968.a n : ℤ) = A090569 (n + 1)

end A090569

/-! ## A090569.P5602088444619369122

`2*(floor(n/2)-a(floor(n/2)))+3` with `a(0)=1`
-/

namespace A090569.P5602088444619369122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (⌊(n : ℚ) / 2⌋ - a ⌊(n : ℚ) / 2⌋.toNat) + 3

end

end A090569.P5602088444619369122

namespace A090569

/-- `2*(floor(n/2)-a(floor(n/2)))+3` -/
def P5602088444619369122.Spec : Prop :=
  ∀ n, P5602088444619369122.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P17885564529260380571

`xor(n%2-2*a(floor(n/2)), xor(n, -1))` with `a(0)=1`
-/

namespace A090569.P17885564529260380571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (((n % 2 : ℕ) : ℤ) - 2 * a ⌊(n : ℚ) / 2⌋.toNat) (Int.xor (n : ℤ) (-1))

end

end A090569.P17885564529260380571

namespace A090569

/-- `xor(n%2-2*a(floor(n/2)), xor(n, -1))` -/
def P17885564529260380571.Spec : Prop :=
  ∀ n, P17885564529260380571.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P9570533631381420289

`A088442(floor(n/2))`
-/

namespace A090569.P9570533631381420289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088442 ⌊(n : ℚ) / 2⌋.toNat

end

end A090569.P9570533631381420289

namespace A090569

/-- `A088442(floor(n/2))` -/
def P9570533631381420289.Spec : Prop :=
  ∀ n, P9570533631381420289.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P53149324906022790

`1+n-A063694(n)`
-/

namespace A090569.P53149324906022790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - A063694 n

end

end A090569.P53149324906022790

namespace A090569

/-- `1+n-A063694(n)` -/
def P53149324906022790.Spec : Prop :=
  ∀ n, P53149324906022790.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P11056173534645632065

`xor(n, A063694(xor(1, n)))`
-/

namespace A090569.P11056173534645632065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A063694 (Nat.xor 1 n))

end

end A090569.P11056173534645632065

namespace A090569

/-- `xor(n, A063694(xor(1, n)))` -/
def P11056173534645632065.Spec : Prop :=
  ∀ n, P11056173534645632065.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P5498561443139891302

`n+1-A004514(n)/2`
-/

namespace A090569.P5498561443139891302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A004514 n : ℚ) / 2

end

end A090569.P5498561443139891302

namespace A090569

/-- `n+1-A004514(n)/2` -/
def P5498561443139891302.Spec : Prop :=
  ∀ n, P5498561443139891302.a n = (A090569 (n + 1) : ℚ)

end A090569

/-! ## A090569.P15891976122613333178

`A004442(A063695(n))`
-/

namespace A090569.P15891976122613333178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A063695 n).toNat

end

end A090569.P15891976122613333178

namespace A090569

/-- `A004442(A063695(n))` -/
def P15891976122613333178.Spec : Prop :=
  ∀ n, P15891976122613333178.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P18075762265834633044

`A004514(A004526(n))+1`
-/

namespace A090569.P18075762265834633044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004514 (A004526 n).toNat + 1

end

end A090569.P18075762265834633044

namespace A090569

/-- `A004514(A004526(n))+1` -/
def P18075762265834633044.Spec : Prop :=
  ∀ n, P18075762265834633044.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P9806403445805416468

`A062880(A059906(n))+1`
-/

namespace A090569.P9806403445805416468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062880 (A059906 n).toNat + 1

end

end A090569.P9806403445805416468

namespace A090569

/-- `A062880(A059906(n))+1` -/
def P9806403445805416468.Spec : Prop :=
  ∀ n, P9806403445805416468.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P14918346156290742865

`xor(A004442(n), A063694(n))`
-/

namespace A090569.P14918346156290742865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A004442 n) (A063694 n)

end

end A090569.P14918346156290742865

namespace A090569

/-- `xor(A004442(n), A063694(n))` -/
def P14918346156290742865.Spec : Prop :=
  ∀ n, P14918346156290742865.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P12675182155041203761

`A317050(A004514(n))+n+1`
-/

namespace A090569.P12675182155041203761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317050 (A004514 n).toNat + (n + 1 : ℤ)

end

end A090569.P12675182155041203761

namespace A090569

/-- `A317050(A004514(n))+n+1` -/
def P12675182155041203761.Spec : Prop :=
  ∀ n, P12675182155041203761.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P4060119449639074955

`n+1-A000695(A059905(n))`
-/

namespace A090569.P4060119449639074955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000695 (A059905 n).toNat

end

end A090569.P4060119449639074955

namespace A090569

/-- `n+1-A000695(A059905(n))` -/
def P4060119449639074955.Spec : Prop :=
  ∀ n, P4060119449639074955.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P368502228758374674

`A000265(n+2-A053985(n))`
-/

namespace A090569.P368502228758374674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 ((n + 2 : ℤ) - A053985 n).toNat

end

end A090569.P368502228758374674

namespace A090569

/-- `A000265(n+2-A053985(n))` -/
def P368502228758374674.Spec : Prop :=
  ∀ n, P368502228758374674.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P6556020005743593525

`1-(A053985(n)-A063694(n))`
-/

namespace A090569.P6556020005743593525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A053985 n - A063694 n)

end

end A090569.P6556020005743593525

namespace A090569

/-- `1-(A053985(n)-A063694(n))` -/
def P6556020005743593525.Spec : Prop :=
  ∀ n, P6556020005743593525.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P17472427791567288414

`xor(A006015(n), A057300(n))+1`
-/

namespace A090569.P17472427791567288414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A006015 n) (A057300 n) + 1

end

end A090569.P17472427791567288414

namespace A090569

/-- `xor(A006015(n), A057300(n))+1` -/
def P17472427791567288414.Spec : Prop :=
  ∀ n, P17472427791567288414.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P5156466656806308391

`n+1-A000695(A059253(A163355(n)))`
-/

namespace A090569.P5156466656806308391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000695 (A059253 (A163355 n).toNat).toNat

end

end A090569.P5156466656806308391

namespace A090569

/-- `n+1-A000695(A059253(A163355(n)))` -/
def P5156466656806308391.Spec : Prop :=
  ∀ n, P5156466656806308391.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P9067151439439428869

`A317050(1-A053985(n)+n)`
-/

namespace A090569.P9067151439439428869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317050 (1 - A053985 n + (n : ℤ)).toNat

end

end A090569.P9067151439439428869

namespace A090569

/-- `A317050(1-A053985(n)+n)` -/
def P9067151439439428869.Spec : Prop :=
  ∀ n, P9067151439439428869.a n = A090569 (n + 1)

end A090569

/-! ## A090569.P16350043094546886078

`A053985(A003188(n+1-A053985(n)))`
-/

namespace A090569.P16350043094546886078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053985 (A003188 ((n + 1 : ℤ) - A053985 n).toNat).toNat

end

end A090569.P16350043094546886078

namespace A090569

/-- `A053985(A003188(n+1-A053985(n)))` -/
def P16350043094546886078.Spec : Prop :=
  ∀ n, P16350043094546886078.a n = A090569 (n + 1)

end A090569

/-!
# A090570: Numbers that are congruent to {0, 1} mod 9.

The programs for A090570, the canonical program `A090570.P6286571447887883360` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090570 has offset 1).

The definition of A090570 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A090570.anchor (n : ℕ) (hn : 1 ≤ n) : A090570 n = (Nat.nth (fun k => k % 9 ∈ ({0, 1} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A090.A090570`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A090570.P9582486765148348050

`ogf((x+8x^2)/(1-x-x^2+x^3))`
-/

namespace A090570.P9582486765148348050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8] [1, -1, -1, 1] n

end

end A090570.P9582486765148348050

namespace A090570

/-- `ogf((x+8x^2)/(1-x-x^2+x^3))` -/
def P9582486765148348050.Spec : Prop :=
  ∀ n, P9582486765148348050.a n = A090570 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9582486765148348050.correct : P9582486765148348050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A090570, Nat.add_sub_cancel, A090570.P9582486765148348050.a, A090570.P6286571447887883360.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A090570

/-! ## A090570.P6286571447887883360

`9*(n+1)-a(n-1)-17` with `a(0)=0`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090570

/-- `9*(n+1)-a(n-1)-17` -/
def P6286571447887883360.Spec : Prop :=
  ∀ n, P6286571447887883360.a n = A090570 (n + 1)

theorem P6286571447887883360.correct : P6286571447887883360.Spec := by
  intro n
  simp only [A090570, Nat.add_sub_cancel]

end A090570

/-! ## A090570.P1681031057392937890

`9*(n+1)/2-25/4-7*(-1)^(n+1)/4`
-/

namespace A090570.P1681031057392937890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * (n + 1) : ℚ) / 2 - (25 : ℚ) / 4 - (7 * (-1) ^ (n + 1) : ℚ) / 4

end

end A090570.P1681031057392937890

namespace A090570

/-- `9*(n+1)/2-25/4-7*(-1)^(n+1)/4` -/
def P1681031057392937890.Spec : Prop :=
  ∀ n, P1681031057392937890.a n = (A090570 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1681031057392937890.correct : P1681031057392937890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A090570, Nat.add_sub_cancel, A090570.P1681031057392937890.a, A090570.P6286571447887883360.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A090570, Nat.add_sub_cancel, A090570.P1681031057392937890.a, A090570.P6286571447887883360.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A090570

/-! ## A090570.P17702639093744366752

`record[n/(n%9)!]`
-/

namespace A090570.P17702639093744366752
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial (n % 9) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090570.P17702639093744366752

namespace A090570

/-- `record[n/(n%9)!]` -/
def P17702639093744366752.Spec : Prop :=
  ∀ n, P17702639093744366752.a n = (A090570 (n + 1) : ℚ)

end A090570

/-! ## A090570.P7136330921936533099

`9+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A090570.P7136330921936533099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  9 + a (n - 2)

end

end A090570.P7136330921936533099

namespace A090570

/-- `9+a(n-2)` -/
def P7136330921936533099.Spec : Prop :=
  ∀ n, (P7136330921936533099.a n : ℤ) = A090570 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7136330921936533099.correct : P7136330921936533099.Spec := by
  sequence_tactic Tactics.keepers_merged [A090570] [A090570.P7136330921936533099.a, A090570.P6286571447887883360.a] []

end A090570

/-! ## A090570.P17228739637910398661

`∑[C(8, a(n-1))]` with `a(0)=0`
-/

namespace A090570.P17228739637910398661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.choose 8 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090570.P17228739637910398661

namespace A090570

/-- `∑[C(8, a(n-1))]` -/
def P17228739637910398661.Spec : Prop :=
  ∀ n, (P17228739637910398661.a n : ℤ) = A090570 (n + 1)

end A090570

/-! ## A090570.P198660731561746480

`record[n-dr(n^5)²]`
-/

namespace A090570.P198660731561746480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.digitalRoot (n ^ 5 : ℤ) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090570.P198660731561746480

namespace A090570

/-- `record[n-dr(n^5)²]` -/
def P198660731561746480.Spec : Prop :=
  ∀ n, P198660731561746480.a n = A090570 (n + 1)

end A090570

/-! ## A090570.P6514901473571813023

`∑[9-a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A090570.P6514901473571813023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  9 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090570.P6514901473571813023

namespace A090570

/-- `∑[9-a(n-1)]` -/
def P6514901473571813023.Spec : Prop :=
  ∀ n, P6514901473571813023.a n = A090570 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6514901473571813023.correct : P6514901473571813023.Spec := by
  sequence_tactic Tactics.keepers_merged [A090570] [A090570.P6514901473571813023.f1, A090570.P6514901473571813023.a, A090570.P6286571447887883360.a] []

end A090570

/-! ## A090570.P14899053471885662145

`∑[floor(8^((n-1)%2))]`
-/

namespace A090570.P14899053471885662145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) 2 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090570.P14899053471885662145

namespace A090570

/-- `∑[floor(8^((n-1)%2))]` -/
def P14899053471885662145.Spec : Prop :=
  ∀ n, P14899053471885662145.a n = A090570 (n + 1)

end A090570

/-! ## A090570.P7569931854093828383

`∑[∑[ogf((x+8x^2)/(1+x))]]`
-/

namespace A090570.P7569931854093828383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090570.P7569931854093828383

namespace A090570

/-- `∑[∑[ogf((x+8x^2)/(1+x))]]` -/
def P7569931854093828383.Spec : Prop :=
  ∀ n, P7569931854093828383.a n = A090570 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7569931854093828383.correct : P7569931854093828383.Spec := by
  sequence_tactic Tactics.keepers_merged [A090570] [A090570.P7569931854093828383.f2, A090570.P7569931854093828383.f1, A090570.P7569931854093828383.a, A090570.P6286571447887883360.a] []

end A090570

/-! ## A090570.P3035137119240761595

`∑[gcd(n, 2%(n+1))^3]`
-/

namespace A090570.P3035137119240761595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (2 % (n + 1)) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090570.P3035137119240761595

namespace A090570

/-- `∑[gcd(n, 2%(n+1))^3]` -/
def P3035137119240761595.Spec : Prop :=
  ∀ n, (P3035137119240761595.a n : ℤ) = A090570 (n + 1)

end A090570

/-! ## A090570.P11390105143593339960

`lt[n*(dr(n+1)-2), 1]`
-/

namespace A090570.P11390105143593339960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℤ) - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A090570.P11390105143593339960

namespace A090570

/-- `lt[n*(dr(n+1)-2), 1]` -/
def P11390105143593339960.Spec : Prop :=
  ∀ n, (P11390105143593339960.a n : ℤ) = A090570 (n + 1)

end A090570

/-! ## A090570.P1006922203737580069

`∑[dr(comp[3*(n+1)]^3)]`
-/

namespace A090570.P1006922203737580069
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 3 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090570.P1006922203737580069

namespace A090570

/-- `∑[dr(comp[3*(n+1)]^3)]` -/
def P1006922203737580069.Spec : Prop :=
  ∀ n, (P1006922203737580069.a n : ℤ) = A090570 (n + 1)

end A090570

/-! ## A090570.P13803430876176624439

`lt[dr(n+1)+n, n+3]`
-/

namespace A090570.P13803430876176624439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 1 : ℤ) + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A090570.P13803430876176624439

namespace A090570

/-- `lt[dr(n+1)+n, n+3]` -/
def P13803430876176624439.Spec : Prop :=
  ∀ n, (P13803430876176624439.a n : ℤ) = A090570 (n + 1)

end A090570

/-! ## A090570.P10011454316672611276

`record[n-4*dr((2*n)²)]`
-/

namespace A090570.P10011454316672611276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (4 * SequenceMachineLib.digitalRoot ((2 * n) ^ 2 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090570.P10011454316672611276

namespace A090570

/-- `record[n-4*dr((2*n)²)]` -/
def P10011454316672611276.Spec : Prop :=
  ∀ n, P10011454316672611276.a n = A090570 (n + 1)

end A090570

/-! ## A090570.P12751479422293096192

`record[n/(dr(n+1)-1)!]`
-/

namespace A090570.P12751479422293096192
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial ((SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℤ) - 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090570.P12751479422293096192

namespace A090570

/-- `record[n/(dr(n+1)-1)!]` -/
def P12751479422293096192.Spec : Prop :=
  ∀ n, P12751479422293096192.a n = (A090570 (n + 1) : ℚ)

end A090570

/-! ## A090570.P3844637076227189113

`lt[1, val((n+3)²+2*n, 3)]`
-/

namespace A090570.P3844637076227189113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 3) ^ 2 + 2 * n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A090570.P3844637076227189113

namespace A090570

/-- `lt[1, val((n+3)²+2*n, 3)]` -/
def P3844637076227189113.Spec : Prop :=
  ∀ n, (P3844637076227189113.a n : ℤ) = A090570 (n + 1)

end A090570

/-! ## A090570.P3213833524666663648

`lt[(n-1)*dr(n), 2*n]-1`
-/

namespace A090570.P3213833524666663648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A090570.P3213833524666663648

namespace A090570

/-- `lt[(n-1)*dr(n), 2*n]-1` -/
def P3213833524666663648.Spec : Prop :=
  ∀ n, P3213833524666663648.a n = A090570 (n + 1)

end A090570

/-! ## A090570.P14748144157458291476

`record[n+1-(dr(n+1)-1)!]`
-/

namespace A090570.P14748144157458291476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Nat.factorial ((SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℤ) - 1).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090570.P14748144157458291476

namespace A090570

/-- `record[n+1-(dr(n+1)-1)!]` -/
def P14748144157458291476.Spec : Prop :=
  ∀ n, P14748144157458291476.a n = A090570 (n + 1)

end A090570

/-! ## A090570.P11788026914246330918

`record[n+1-dr((2*n+1)^5)]`
-/

namespace A090570.P11788026914246330918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.digitalRoot ((2 * n + 1) ^ 5 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090570.P11788026914246330918

namespace A090570

/-- `record[n+1-dr((2*n+1)^5)]` -/
def P11788026914246330918.Spec : Prop :=
  ∀ n, P11788026914246330918.a n = A090570 (n + 1)

end A090570

/-!
# A090572: Number of configurations of the 3-dimensional 2 X 2 X 2 sliding cube puzzle that require a minimum of n moves to be reached.

The programs for A090572, there is no canonical definition to state claims against.
-/

/-! ## A090572.P7362355966605090594

`A163876(n)-A036627(A184974(n))`
-/

namespace A090572.P7362355966605090594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163876 n - A036627 (A184974 n).toNat

end

end A090572.P7362355966605090594

/-! ## A090572.P16212504807768380828

`A163876(n)-A241379(A185255(3*(n+1)))²`
-/

namespace A090572.P16212504807768380828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163876 n - A241379 (A185255 (3 * (n + 1))).toNat ^ 2

end

end A090572.P16212504807768380828

/-!
# A090573: Number of configurations of the 3-dimensional 3 X 3 X 3 sliding cube puzzle that require a minimum of n moves to be reached, starting with the empty space at one of the enclosing cube corners.

The programs for A090573, there is no canonical definition to state claims against.
-/

/-! ## A090573.P3279634028198757854

`A156562(or(2*3^n-∑[2^n], C(n, 2)))`
-/

namespace A090573.P3279634028198757854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156562 (Int.lor ((2 * 3 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) (Nat.choose n 2 : ℤ)).toNat

end

end A090573.P3279634028198757854

/-! ## A090573.P8055290230237117150

`A278085(A293070(n))`
-/

namespace A090573.P8055290230237117150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278085 (A293070 n).toNat

end

end A090573.P8055290230237117150

/-!
# A090574: Number of configurations of the 3-dimensional 3 X 3 X 3 sliding cube puzzle that require a minimum of n moves to be reached, starting with the empty space in the center of the combination cube.

The programs for A090574, there is no canonical definition to state claims against.
-/

/-! ## A090574.P2888152261866846976

`record[A005875(A081674(n))]`
-/

namespace A090574.P2888152261866846976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005875 (A081674 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090574.P2888152261866846976

/-! ## A090574.P16993421526566381236

`record[A004013(A236392(n))]`
-/

namespace A090574.P16993421526566381236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004013 (A236392 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090574.P16993421526566381236

/-!
# A090575: Number of configurations of the 3-dimensional 3 X 3 X 3 sliding cube puzzle that require a minimum of n moves to be reached, starting with the empty space at the center of one of the 6 faces of the combination cube.

The programs for A090575, there is no canonical definition to state claims against.
-/

/-! ## A090575.P10269763378349074712

`A062762(3*n+1)-A362681(A362660(n))`
-/

namespace A090575.P10269763378349074712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062762 (3 * n + 1) - A362681 (A362660 n).toNat

end

end A090575.P10269763378349074712

/-!
# A090576: Number of configurations of the 3-dimensional 3 X 3 X 3 sliding cube puzzle that require a minimum of n moves to be reached, starting with the empty space at mid-side of one of the 12 edges of the combination cube.

The programs for A090576, there is no canonical definition to state claims against.
-/

/-! ## A090576.P550605418300754482

`A276216(A255631(n))`
-/

namespace A090576.P550605418300754482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276216 (A255631 n).toNat

end

end A090576.P550605418300754482

/-! ## A090576.P16249368646983966121

`A226190(Δ[A033505(n)])`
-/

namespace A090576.P16249368646983966121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (f1 (n + 1) - f1 n).toNat

end

end A090576.P16249368646983966121

/-!
# A090577: Number of configurations of a variant of the 3-dimensional 3 X 3 X 3 sliding cube puzzle that require a minimum of n moves to be reached, starting with the empty space at one of the enclosing cube corners.

The programs for A090577, there is no canonical definition to state claims against.
-/

/-! ## A090577.P662717553529890072

`A174873(A018002(n))`
-/

namespace A090577.P662717553529890072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174873 (A018002 n).toNat

end

end A090577.P662717553529890072

/-! ## A090577.P9583194027673520526

`A053447(abs(A298308(n)))`
-/

namespace A090577.P9583194027673520526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 |A298308 n|.toNat

end

end A090577.P9583194027673520526

/-!
# A090578: Number of configurations of a variant of the 3-dimensional 3 X 3 X 3 sliding cube puzzle that require a minimum of n moves to be reached, starting with the empty space at mid-edge of one of the 12 edges of the combination cube.

The programs for A090578, there is no canonical definition to state claims against.
-/

/-! ## A090578.P16630919629373305880

`Δ[A359402(A260668(n))]`
-/

namespace A090578.P16630919629373305880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359402 (A260668 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090578.P16630919629373305880

/-! ## A090578.P360811176697559649

`A182195(A000991(n+1))`
-/

namespace A090578.P360811176697559649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182195 (A000991 (n + 1)).toNat

end

end A090578.P360811176697559649

/-!
# A090579: Number of numbers with 4 decimal digits and sum of digits = n.

The programs for A090579, there is no canonical definition to state claims against.
-/

/-! ## A090579.P16924943138896425454

`A289410(n+55)`
-/

namespace A090579.P16924943138896425454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289410 (n + 55)

end

end A090579.P16924943138896425454

/-! ## A090579.P4494666480014461466

`∑[∑[dr(A345406(n+2))]]`
-/

namespace A090579.P4494666480014461466
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A345406 (n + 2))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090579.P4494666480014461466

/-! ## A090579.P4878659210567856944

`∑[∑[dr(A270393(n+1))]]`
-/

namespace A090579.P4878659210567856944
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A270393 (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090579.P4878659210567856944

/-! ## A090579.P14027562283397040708

`∑[∑[A353907(n+1)%15]]`
-/

namespace A090579.P14027562283397040708
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A353907 (n + 1)) 15

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090579.P14027562283397040708

/-! ## A090579.P277411002758180571

`record[A058187(n)-A165878(n)]`
-/

namespace A090579.P277411002758180571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058187 n - A165878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090579.P277411002758180571

/-!
# A090580: Number of numbers with 5 decimal digits and sum of digits = n.

The programs for A090580, there is no canonical definition to state claims against.
-/

/-! ## A090580.P10766766584179680454

`A289410(n+91)`
-/

namespace A090580.P10766766584179680454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289410 (n + 91)

end

end A090580.P10766766584179680454

/-! ## A090580.P6836772679456997081

`∑[∑[∑[A092596(n+1)%10]]]`
-/

namespace A090580.P6836772679456997081
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092596 (n + 1)) 10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090580.P6836772679456997081

/-! ## A090580.P6315071697931235061

`A143129(A217838(n))`
-/

namespace A090580.P6315071697931235061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143129 (A217838 n).toNat

end

end A090580.P6315071697931235061

/-! ## A090580.P13411546396576278696

`∑[A090579(A082216(n)+1)]`
-/

namespace A090580.P13411546396576278696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090579 (A082216 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090580.P13411546396576278696

/-! ## A090580.P14559122389605343716

`∑[A090579(A345406(n+1)+1)]`
-/

namespace A090580.P14559122389605343716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090579 (A345406 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090580.P14559122389605343716

/-!
# A090581: Number of numbers with 6 decimal digits and sum of digits = n.

The programs for A090581, there is no canonical definition to state claims against.
-/

/-! ## A090581.P15891493539292798700

`xor(A022307(A255379(n+1)), A189980(2*n))`
-/

namespace A090581.P15891493539292798700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A022307 (A255379 (n + 1)).toNat) (A189980 (2 * n + 10))

end

end A090581.P15891493539292798700

/-! ## A090581.P14237324185799481310

`a(n-1)+C(n+4, 4)-A025441(n^3*∑{d}[n, #])` with `a(0)=1`
-/

namespace A090581.P14237324185799481310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((Nat.choose (n + 4) 4 : ℤ) - A025441 (n ^ 3 * (∑ d ∈ Nat.divisors (f1 n), d)))

end

end A090581.P14237324185799481310

/-! ## A090581.P11070683059724327848

`A143130(A217838(n))`
-/

namespace A090581.P11070683059724327848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143130 (A217838 n).toNat

end

end A090581.P11070683059724327848

/-! ## A090581.P5885769665432405047

`record[A143130(A000929(n))]`
-/

namespace A090581.P5885769665432405047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143130 (A000929 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090581.P5885769665432405047

/-! ## A090581.P17579192244377404056

`record[A143130(A341165(n))]`
-/

namespace A090581.P17579192244377404056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143130 (A341165 (n + 28)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090581.P17579192244377404056

/-!
# A090582: T(n, k) = Sum_{j=0..n-k} (-1)^j*binomial(n - k + 1, j)*(n - k + 1 - j)^n. Triangle read by rows, T(n, k) for 1 <= k <= n.

The programs for A090582, the canonical program `A090582.P17744749519725678398` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090582 has offset 1).

The definition of A090582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090582.P17744749519725678398

`(row(n)-col(n)+1)*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090582

/-- `(row(n)-col(n)+1)*(T(n-1,k-1)+T(n-1,k))` -/
def P17744749519725678398.Spec : Prop :=
  ∀ n, P17744749519725678398.a n = A090582 (n + 1)

theorem P17744749519725678398.correct : P17744749519725678398.Spec := by
  intro n
  simp only [A090582, Nat.add_sub_cancel]

end A090582

/-! ## A090582.P4589648356598377041

`(T(n-1,k)+T(n-1,k-1))*A004736(n+1)` with `a(0)=1`
-/

namespace A090582.P4589648356598377041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) * A004736 (n + 1)

end

end A090582.P4589648356598377041

namespace A090582

/-- `(T(n-1,k)+T(n-1,k-1))*A004736(n+1)` -/
def P4589648356598377041.Spec : Prop :=
  ∀ n, P4589648356598377041.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P3537720938158067860

`(A025581(n)+1)*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A090582.P3537720938158067860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A025581 n + 1) * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A090582.P3537720938158067860

namespace A090582

/-- `(A025581(n)+1)*(T(n-1,k)+T(n-1,k-1))` -/
def P3537720938158067860.Spec : Prop :=
  ∀ n, P3537720938158067860.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P12962061205097685838

`(row(n)+1-col(n))*A130850(n)`
-/

namespace A090582.P12962061205097685838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * A130850 n

end

end A090582.P12962061205097685838

namespace A090582

/-- `(row(n)+1-col(n))*A130850(n)` -/
def P12962061205097685838.Spec : Prop :=
  ∀ n, P12962061205097685838.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P13619357076781591323

`A212012(n+1)/2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A090582.P13619357076781591323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A212012 (n + 1) : ℚ) / 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A090582.P13619357076781591323

namespace A090582

/-- `A212012(n+1)/2*(T(n-1,k-1)+T(n-1,k))` -/
def P13619357076781591323.Spec : Prop :=
  ∀ n, P13619357076781591323.a n = (A090582 (n + 1) : ℚ)

end A090582

/-! ## A090582.P2019341339497974010

`A004736(n+1)*A130850(n)`
-/

namespace A090582.P2019341339497974010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A130850 n

end

end A090582.P2019341339497974010

namespace A090582

/-- `A004736(n+1)*A130850(n)` -/
def P2019341339497974010.Spec : Prop :=
  ∀ n, P2019341339497974010.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P6898207358509088505

`(A025581(n)+1)*A130850(n)`
-/

namespace A090582.P6898207358509088505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025581 n + 1) * A130850 n

end

end A090582.P6898207358509088505

namespace A090582

/-- `(A025581(n)+1)*A130850(n)` -/
def P6898207358509088505.Spec : Prop :=
  ∀ n, P6898207358509088505.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P3865696198722392582

`abs(A004736(n+1)*A075263(n))`
-/

namespace A090582.P3865696198722392582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A004736 (n + 1) * A075263 n|

end

end A090582.P3865696198722392582

namespace A090582

/-- `abs(A004736(n+1)*A075263(n))` -/
def P3865696198722392582.Spec : Prop :=
  ∀ n, P3865696198722392582.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P11064190957515096300

`abs((A025581(n)+1)*A075263(n))`
-/

namespace A090582.P11064190957515096300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A025581 n + 1) * A075263 n|

end

end A090582.P11064190957515096300

namespace A090582

/-- `abs((A025581(n)+1)*A075263(n))` -/
def P11064190957515096300.Spec : Prop :=
  ∀ n, P11064190957515096300.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P13732587209515133655

`A019538(A038722(n+1))`
-/

namespace A090582.P13732587209515133655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019538 (A038722 (n + 1)).toNat

end

end A090582.P13732587209515133655

namespace A090582

/-- `A019538(A038722(n+1))` -/
def P13732587209515133655.Spec : Prop :=
  ∀ n, P13732587209515133655.a n = A090582 (n + 1)

end A090582

/-! ## A090582.P12715109055408255365

`A131689(A099375(n)+1+n)`
-/

namespace A090582.P12715109055408255365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 (A099375 n + 1 + (n : ℤ)).toNat

end

end A090582.P12715109055408255365

namespace A090582

/-- `A131689(A099375(n)+1+n)` -/
def P12715109055408255365.Spec : Prop :=
  ∀ n, P12715109055408255365.a n = A090582 (n + 1)

end A090582

/-!
# A090583: Gosper's approximation to n!, sqrt((2*n+1/3)*Pi)*n^n/e^n, rounded to nearest integer.

The programs for A090583, the canonical program `A090583.P3426733957663163184` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090583 has offset 0).

The definition of A090583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090583.P3426733957663163184

`round(sqrt((2*n+1/3)*π)*n^n/exp(n))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090583

/-- `round(sqrt((2*n+1/3)*π)*n^n/exp(n))` -/
def P3426733957663163184.Spec : Prop :=
  ∀ n, P3426733957663163184.a n = A090583 n

theorem P3426733957663163184.correct : P3426733957663163184.Spec := by
  intro n
  simp only [A090583]

end A090583

/-! ## A090583.P9194579322286503045

`n!-A029837(A309861(n))`
-/

namespace A090583.P9194579322286503045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A029837 (A309861 n).toNat

end

end A090583.P9194579322286503045

namespace A090583

/-- `n!-A029837(A309861(n))` -/
def P9194579322286503045.Spec : Prop :=
  ∀ n, P9194579322286503045.a n = A090583 n

end A090583

/-! ## A090583.P6824616274912031711

`n!-A363808(A001790(n))`
-/

namespace A090583.P6824616274912031711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A363808 (A001790 n).toNat

end

end A090583.P6824616274912031711

namespace A090583

/-- `n!-A363808(A001790(n))` -/
def P6824616274912031711.Spec : Prop :=
  ∀ n, P6824616274912031711.a n = A090583 n

end A090583

/-! ## A090583.P4155324574164579603

`n!-A101606(A116754(n+1))`
-/

namespace A090583.P4155324574164579603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A101606 (A116754 (n + 1)).toNat

end

end A090583.P4155324574164579603

namespace A090583

/-- `n!-A101606(A116754(n+1))` -/
def P4155324574164579603.Spec : Prop :=
  ∀ n, P4155324574164579603.a n = A090583 n

end A090583

/-! ## A090583.P12286116856581429842

`n!-A059984(A281921(n+1))`
-/

namespace A090583.P12286116856581429842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A059984 (A281921 (n + 1)).toNat

end

end A090583.P12286116856581429842

namespace A090583

/-- `n!-A059984(A281921(n+1))` -/
def P12286116856581429842.Spec : Prop :=
  ∀ n, P12286116856581429842.a n = A090583 n

end A090583

/-!
# A090584: Smallest number m >= 0 such that n with m threes appended yields a prime or -1 if no such m exists.

The programs for A090584, there is no canonical definition to state claims against.
-/

/-! ## A090584.P2755521163978781857

`A005171(n+1)*A372262(n+1)`
-/

namespace A090584.P2755521163978781857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1) * A372262 (n + 1)

end

end A090584.P2755521163978781857

/-! ## A090584.P768453138317353590

`A000007(A049084(n+1))*A372262(n+1)`
-/

namespace A090584.P768453138317353590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A049084 (n + 1)).toNat * A372262 (n + 1)

end

end A090584.P768453138317353590

/-! ## A090584.P17829535177152772560

`A090464(n+1)/A363922(n+1)*A372262(n+1)`
-/

namespace A090584.P17829535177152772560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090464 (n + 1) : ℚ) / (A363922 (n + 1) : ℚ) * (A372262 (n + 1) : ℚ)

end

end A090584.P17829535177152772560

/-! ## A090584.P7204155776936371796

`A090465(n+1)*A372262(n+1)/A373201(n+1)`
-/

namespace A090584.P7204155776936371796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090465 (n + 1) * A372262 (n + 1) : ℚ) / (A373201 (n + 1) : ℚ)

end

end A090584.P7204155776936371796

/-! ## A090584.P8930113101531648211

`A083747(n+1)/A069568(n+1)*A372262(n+1)`
-/

namespace A090584.P8930113101531648211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083747 (n + 1) : ℚ) / (A069568 (n + 1) : ℚ) * (A372262 (n + 1) : ℚ)

end

end A090584.P8930113101531648211

/-!
# A090585: Numerator of (Sum_{k=1..n} k) / (Product_{k=1..n} k).

The programs for A090585, the canonical program `A090585.P1780375409639487715` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090585 has offset 1).

The definition of A090585 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090585.P1780375409639487715

`A000217(n+1)/A069268(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A090585

/-- `A000217(n+1)/A069268(n+1)` -/
def P1780375409639487715.Spec : Prop :=
  ∀ n, P1780375409639487715.a n = (A090585 (n + 1) : ℚ)

end A090585

/-! ## A090585.P819830099292716864

`gcd((n+1)*(n+2)/2, (n+1)!+1)`
-/

namespace A090585.P819830099292716864
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (((n + 1) * (n + 2) : ℚ) / 2)) (Nat.factorial (n + 1) + 1 : ℤ)

end

end A090585.P819830099292716864

namespace A090585

/-- `gcd((n+1)*(n+2)/2, (n+1)!+1)` -/
def P819830099292716864.Spec : Prop :=
  ∀ n, (P819830099292716864.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P14403330268619791520

`(n+2)/gcd(A062119(n+1), n+2)`
-/

namespace A090585.P14403330268619791520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Int.gcd (A062119 (n + 1)) (n + 2 : ℤ) : ℚ)

end

end A090585.P14403330268619791520

namespace A090585

/-- `(n+2)/gcd(A062119(n+1), n+2)` -/
def P14403330268619791520.Spec : Prop :=
  ∀ n, P14403330268619791520.a n = (A090585 (n + 1) : ℚ)

end A090585

/-! ## A090585.P14463148610154552064

`or(1, C(∏{p}[n+2, #-1], n))`
-/

namespace A090585.P14463148610154552064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)).toNat n)

end

end A090585.P14463148610154552064

namespace A090585

/-- `or(1, C(∏{p}[n+2, #-1], n))` -/
def P14463148610154552064.Spec : Prop :=
  ∀ n, (P14463148610154552064.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P4339392841872644752

`∏{p}[n+2, C(#, #%(n+1))]`
-/

namespace A090585.P4339392841872644752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.choose p (p % (n + 1))

end

end A090585.P4339392841872644752

namespace A090585

/-- `∏{p}[n+2, C(#, #%(n+1))]` -/
def P4339392841872644752.Spec : Prop :=
  ∀ n, (P4339392841872644752.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P16326925092989594555

`and(n+1, ∏{p}[n+2, C(#, n+1)])+1`
-/

namespace A090585.P16326925092989594555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (∏ p ∈ Nat.primeFactors (f1 n), Nat.choose p (n + 1)) + 1

end

end A090585.P16326925092989594555

namespace A090585

/-- `and(n+1, ∏{p}[n+2, C(#, n+1)])+1` -/
def P16326925092989594555.Spec : Prop :=
  ∀ n, (P16326925092989594555.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P3201431120571494380

`A119690(n+1)+1`
-/

namespace A090585.P3201431120571494380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119690 (n + 1) + 1

end

end A090585.P3201431120571494380

namespace A090585

/-- `A119690(n+1)+1` -/
def P3201431120571494380.Spec : Prop :=
  ∀ n, P3201431120571494380.a n = A090585 (n + 1)

end A090585

/-! ## A090585.P10686430384188050342

`gcd(n+2, A110560(n))`
-/

namespace A090585.P10686430384188050342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A110560 n)

end

end A090585.P10686430384188050342

namespace A090585

/-- `gcd(n+2, A110560(n))` -/
def P10686430384188050342.Spec : Prop :=
  ∀ n, (P10686430384188050342.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P4404819230103681630

`∑[n+1]/A069268(n+1)`
-/

namespace A090585.P4404819230103681630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A069268 (n + 1) : ℚ)

end

end A090585.P4404819230103681630

namespace A090585

/-- `∑[n+1]/A069268(n+1)` -/
def P4404819230103681630.Spec : Prop :=
  ∀ n, P4404819230103681630.a n = (A090585 (n + 1) : ℚ)

end A090585

/-! ## A090585.P14784436564275282535

`A110560(n+1-a(n-1))` with `a(0)=1`
-/

namespace A090585.P14784436564275282535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110560 ((n + 1 : ℤ) - a (n - 1)).toNat

end

end A090585.P14784436564275282535

namespace A090585

/-- `A110560(n+1-a(n-1))` -/
def P14784436564275282535.Spec : Prop :=
  ∀ n, P14784436564275282535.a n = A090585 (n + 1)

end A090585

/-! ## A090585.P11221798121067879814

`A004442(A119690(n+1))`
-/

namespace A090585.P11221798121067879814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A119690 (n + 1)).toNat

end

end A090585.P11221798121067879814

namespace A090585

/-- `A004442(A119690(n+1))` -/
def P11221798121067879814.Spec : Prop :=
  ∀ n, P11221798121067879814.a n = A090585 (n + 1)

end A090585

/-! ## A090585.P15977822346010291401

`A128059(A133622(n+1))`
-/

namespace A090585.P15977822346010291401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128059 (A133622 (n + 1)).toNat

end

end A090585.P15977822346010291401

namespace A090585

/-- `A128059(A133622(n+1))` -/
def P15977822346010291401.Spec : Prop :=
  ∀ n, P15977822346010291401.a n = A090585 (n + 1)

end A090585

/-! ## A090585.P14009990717949660513

`and(A033999(n), A110560(n))`
-/

namespace A090585.P14009990717949660513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A110560 n)

end

end A090585.P14009990717949660513

namespace A090585

/-- `and(A033999(n), A110560(n))` -/
def P14009990717949660513.Spec : Prop :=
  ∀ n, P14009990717949660513.a n = A090585 (n + 1)

end A090585

/-! ## A090585.P1850162530783602670

`A110560(n)%A027760(n+1)`
-/

namespace A090585.P1850162530783602670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A110560 n) (A027760 (n + 1))

end

end A090585.P1850162530783602670

namespace A090585

/-- `A110560(n)%A027760(n+1)` -/
def P1850162530783602670.Spec : Prop :=
  ∀ n, P1850162530783602670.a n = A090585 (n + 1)

end A090585

/-! ## A090585.P11367068242345215973

`gcd(A006414(n), A034694(n+1))`
-/

namespace A090585.P11367068242345215973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006414 n) (A034694 (n + 1))

end

end A090585.P11367068242345215973

namespace A090585

/-- `gcd(A006414(n), A034694(n+1))` -/
def P11367068242345215973.Spec : Prop :=
  ∀ n, (P11367068242345215973.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P6563334033304951855

`gcd(A005718(n), A059843(n+1))`
-/

namespace A090585.P6563334033304951855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005718 n) (A059843 (n + 1))

end

end A090585.P6563334033304951855

namespace A090585

/-- `gcd(A005718(n), A059843(n+1))` -/
def P6563334033304951855.Spec : Prop :=
  ∀ n, (P6563334033304951855.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P9798736085279076695

`gcd(A004256(n), A066169(n+1))`
-/

namespace A090585.P9798736085279076695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004256 n) (A066169 (n + 1))

end

end A090585.P9798736085279076695

namespace A090585

/-- `gcd(A004256(n), A066169(n+1))` -/
def P9798736085279076695.Spec : Prop :=
  ∀ n, (P9798736085279076695.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P3419872542181008160

`gcd(A030661(n+1), A045896(n))`
-/

namespace A090585.P3419872542181008160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A030661 (n + 1)) (A045896 n)

end

end A090585.P3419872542181008160

namespace A090585

/-- `gcd(A030661(n+1), A045896(n))` -/
def P3419872542181008160.Spec : Prop :=
  ∀ n, (P3419872542181008160.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P11911550162087011540

`gcd(A006857(n), A086507(n+1))`
-/

namespace A090585.P11911550162087011540
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006857 n) (A086507 (n + 1))

end

end A090585.P11911550162087011540

namespace A090585

/-- `gcd(A006857(n), A086507(n+1))` -/
def P11911550162087011540.Spec : Prop :=
  ∀ n, (P11911550162087011540.a n : ℤ) = A090585 (n + 1)

end A090585

/-! ## A090585.P3752811100878688877

`gcd(A071054(n), A193873(n+1))`
-/

namespace A090585.P3752811100878688877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071054 n) (A193873 (n + 1))

end

end A090585.P3752811100878688877

namespace A090585

/-- `gcd(A071054(n), A193873(n+1))` -/
def P3752811100878688877.Spec : Prop :=
  ∀ n, (P3752811100878688877.a n : ℤ) = A090585 (n + 1)

end A090585

/-!
# A090586: Denominator of Sum/Product of first n numbers.

The programs for A090586, there is no canonical definition to state claims against.
-/

/-! ## A090586.P2711178868869733510

`A006882(n+1)/A069268(n+1)*A006882(n)`
-/

namespace A090586.P2711178868869733510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006882 (n + 1) : ℚ) / (A069268 (n + 1) : ℚ) * (A006882 n : ℚ)

end

end A090586.P2711178868869733510

/-! ## A090586.P1042986343212376470

`A056971(n+1)/A069268(n+1)*A132862(n+1)`
-/

namespace A090586.P1042986343212376470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056971 (n + 1) : ℚ) / (A069268 (n + 1) : ℚ) * (A132862 (n + 1) : ℚ)

end

end A090586.P1042986343212376470

/-! ## A090586.P2152135746930692648

`A145642(n+1)/A069268(n+1)*A248762(n+1)`
-/

namespace A090586.P2152135746930692648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145642 (n + 1) : ℚ) / (A069268 (n + 1) : ℚ) * (A248762 (n + 1) : ℚ)

end

end A090586.P2152135746930692648

/-! ## A090586.P5477334194687981960

`A248767(n+1)/A069268(n+1)*A248769(n+1)`
-/

namespace A090586.P5477334194687981960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248767 (n + 1) : ℚ) / (A069268 (n + 1) : ℚ) * (A248769 (n + 1) : ℚ)

end

end A090586.P5477334194687981960

/-! ## A090586.P18416436790299212367

`A248770(n+1)/A069268(n+1)*A248772(n+1)`
-/

namespace A090586.P18416436790299212367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248770 (n + 1) : ℚ) / (A069268 (n + 1) : ℚ) * (A248772 (n + 1) : ℚ)

end

end A090586.P18416436790299212367

/-! ## A090586.P5707073589673511387

`A248773(n+1)/A069268(n+1)*A248775(n+1)`
-/

namespace A090586.P5707073589673511387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248773 (n + 1) : ℚ) / (A069268 (n + 1) : ℚ) * (A248775 (n + 1) : ℚ)

end

end A090586.P5707073589673511387

/-! ## A090586.P18265966001445453415

`A093422(∑[1+n])`
-/

namespace A090586.P18265966001445453415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093422 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A090586.P18265966001445453415

/-! ## A090586.P7113212012751653427

`A110561(n+1)/A000217(n+1)*A069268(n+2)`
-/

namespace A090586.P7113212012751653427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110561 (n + 1) : ℚ) / (A000217 (n + 1) : ℚ) * (A069268 (n + 2) : ℚ)

end

end A090586.P7113212012751653427

/-! ## A090586.P6757282883448941652

`lcm(n+2, 2*n!)/(n+2)`
-/

namespace A090586.P6757282883448941652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 2) (2 * Nat.factorial n) : ℚ) / (n + 2 : ℚ)

end

end A090586.P6757282883448941652

/-! ## A090586.P11192191726731402683

`(n+1)!/gcd((n+1)!, ∑[n+1])`
-/

namespace A090586.P11192191726731402683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) / (Nat.gcd (Nat.factorial (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A090586.P11192191726731402683

/-!
# A090588: Number of labeled idempotent groupoids.

The programs for A090588, the canonical program `A090588.P5306948835430638427` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090588 has offset 0).

The definition of A090588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090588.P5306948835430638427

`n^(n²-n)`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090588

/-- `n^(n²-n)` -/
def P5306948835430638427.Spec : Prop :=
  ∀ n, P5306948835430638427.a n = (A090588 n : ℚ)

end A090588

/-! ## A090588.P10454590408429029733

`(n^C(n, 2))²`
-/

namespace A090588.P10454590408429029733
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ Nat.choose n 2) ^ 2

end

end A090588.P10454590408429029733

namespace A090588

/-- `(n^C(n, 2))²` -/
def P10454590408429029733.Spec : Prop :=
  ∀ n, (P10454590408429029733.a n : ℤ) = A090588 n

end A090588

/-! ## A090588.P14657631176119895071

`(n^∑[floor(n²*acot(n))])²`
-/

namespace A090588.P14657631176119895071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℝ) * SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)) ^ 2

end

end A090588.P14657631176119895071

namespace A090588

/-- `(n^∑[floor(n²*acot(n))])²` -/
def P14657631176119895071.Spec : Prop :=
  ∀ n, P14657631176119895071.a n = (A090588 n : ℚ)

end A090588

/-! ## A090588.P358461017958427758

`(n^∑[floor(n/(acot(n)+1))])²`
-/

namespace A090588.P358461017958427758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / (SequenceMachineLib.acot (n : ℝ) + 1)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)) ^ 2

end

end A090588.P358461017958427758

namespace A090588

/-- `(n^∑[floor(n/(acot(n)+1))])²` -/
def P358461017958427758.Spec : Prop :=
  ∀ n, P358461017958427758.a n = (A090588 n : ℚ)

end A090588

/-! ## A090588.P5831614186553298741

`(n^∑[floor(n/2^acot(n))])²`
-/

namespace A090588.P5831614186553298741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / (2 : ℝ) ^ (SequenceMachineLib.acot (n : ℝ))⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)) ^ 2

end

end A090588.P5831614186553298741

namespace A090588

/-- `(n^∑[floor(n/2^acot(n))])²` -/
def P5831614186553298741.Spec : Prop :=
  ∀ n, P5831614186553298741.a n = (A090588 n : ℚ)

end A090588

/-!
# A090590: (1,1) entry of powers of the orthogonal design shown below.

The programs for A090590, the canonical program `A090590.P17300259565815474088` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090590 has offset 1).

The definition of A090590 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090590.P17555821483582949911

`ogf((1-8x)/(1-2x+8x^2))`
-/

namespace A090590.P17555821483582949911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8] [1, -2, 8] n

end

end A090590.P17555821483582949911

namespace A090590

/-- `ogf((1-8x)/(1-2x+8x^2))` -/
def P17555821483582949911.Spec : Prop :=
  ∀ n, P17555821483582949911.a n = A090590 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17555821483582949911.correct : P17555821483582949911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A090590, Nat.add_sub_cancel, A090590.P17555821483582949911.a, A090590.P17300259565815474088.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A090590

/-! ## A090590.P17300259565815474088

`2*a(n-1)-8*a(n-2)` with `a(0)=1, a(1)=-6`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090590

/-- `2*a(n-1)-8*a(n-2)` -/
def P17300259565815474088.Spec : Prop :=
  ∀ n, P17300259565815474088.a n = A090590 (n + 1)

theorem P17300259565815474088.correct : P17300259565815474088.Spec := by
  intro n
  simp only [A090590, Nat.add_sub_cancel]

end A090590

/-! ## A090590.P5752568850329065364

`Δ[ogf(1/(1-2x+8x^2))]`
-/

namespace A090590.P5752568850329065364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090590.P5752568850329065364

namespace A090590

/-- `Δ[ogf(1/(1-2x+8x^2))]` -/
def P5752568850329065364.Spec : Prop :=
  ∀ n, P5752568850329065364.a n = A090590 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5752568850329065364.correct : P5752568850329065364.Spec := by
  sequence_tactic Tactics.keepers_merged [A090590] [A090590.P5752568850329065364.f1, A090590.P5752568850329065364.a, A090590.P17300259565815474088.a] []

end A090590

/-! ## A090590.P11891995708989434783

`∏[2-8/a(n-1)]` with `a(0)=1`
-/

namespace A090590.P11891995708989434783
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  2 - 8 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A090590.P11891995708989434783

namespace A090590

/-- `∏[2-8/a(n-1)]` -/
def P11891995708989434783.Spec : Prop :=
  ∀ n, P11891995708989434783.a n = (A090590 (n + 1) : ℚ)

end A090590

/-! ## A090590.P6558251766536889187

`Δ[A090591(n)]`
-/

namespace A090590.P6558251766536889187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090590.P6558251766536889187

namespace A090590

/-- `Δ[A090591(n)]` -/
def P6558251766536889187.Spec : Prop :=
  ∀ n, P6558251766536889187.a n = A090590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6558251766536889187.correct : P6558251766536889187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090590] [A090590.P6558251766536889187.f1, A090590.P6558251766536889187.a, A090590.P17300259565815474088.a] [A090591, A090591.P17985062745484125868.a]

end A090590

/-! ## A090590.P2100215296048101530

`2^n*A002249(n+1)`
-/

namespace A090590.P2100215296048101530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A002249 (n + 1)

end

end A090590.P2100215296048101530

namespace A090590

/-- `2^n*A002249(n+1)` -/
def P2100215296048101530.Spec : Prop :=
  ∀ n, P2100215296048101530.a n = A090590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2100215296048101530.correct : P2100215296048101530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090590] [A090590.P2100215296048101530.a, A090590.P17300259565815474088.a] [A002249, A002249.P8449786654288110356.a]

end A090590

/-! ## A090590.P9266791329316983343

`Δ[2^n*∑[A078020(n)]]`
-/

namespace A090590.P9266791329316983343
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078020 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090590.P9266791329316983343

namespace A090590

/-- `Δ[2^n*∑[A078020(n)]]` -/
def P9266791329316983343.Spec : Prop :=
  ∀ n, P9266791329316983343.a n = A090590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9266791329316983343.correct : P9266791329316983343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090590] [A090590.P9266791329316983343.f2, A090590.P9266791329316983343.f1, A090590.P9266791329316983343.a, A090590.P17300259565815474088.a] [A078020, A078020.P7054773901734507042.a]

end A090590

/-! ## A090590.P13029478539727748020

`Δ[2^n*A107920(n+1)]`
-/

namespace A090590.P13029478539727748020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A107920 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090590.P13029478539727748020

namespace A090590

/-- `Δ[2^n*A107920(n+1)]` -/
def P13029478539727748020.Spec : Prop :=
  ∀ n, P13029478539727748020.a n = A090590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13029478539727748020.correct : P13029478539727748020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090590] [A090590.P13029478539727748020.f1, A090590.P13029478539727748020.a, A090590.P17300259565815474088.a] [A107920, A107920.P1612071859933460530.a]

end A090590

/-! ## A090590.P2776734668452723534

`A090591(n+1)-A090591(n)`
-/

namespace A090590.P2776734668452723534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090591 (n + 1) - A090591 n

end

end A090590.P2776734668452723534

namespace A090590

/-- `A090591(n+1)-A090591(n)` -/
def P2776734668452723534.Spec : Prop :=
  ∀ n, P2776734668452723534.a n = A090590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2776734668452723534.correct : P2776734668452723534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090590] [A090590.P2776734668452723534.a, A090590.P17300259565815474088.a] [A090591, A090591.P17985062745484125868.a]

end A090590

/-! ## A090590.P1313266064483081572

`∑{#}[floor((n+1)/2), (-1)^#*C(n+1, 2*#)*7^#]`
-/

namespace A090590.P1313266064483081572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose (n + 1) (2 * k) : ℤ) * (7 ^ k : ℤ)

end

end A090590.P1313266064483081572

namespace A090590

/-- `∑{#}[floor((n+1)/2), (-1)^#*C(n+1, 2*#)*7^#]` -/
def P1313266064483081572.Spec : Prop :=
  ∀ n, P1313266064483081572.a n = A090590 (n + 1)

end A090590

/-! ## A090590.P11680497998433060249

`A002249(n+1)/A014551(n+1)*A003665(n+1)`
-/

namespace A090590.P11680497998433060249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002249 (n + 1) : ℚ) / (A014551 (n + 1) : ℚ) * (A003665 (n + 1) : ℚ)

end

end A090590.P11680497998433060249

namespace A090590

/-- `A002249(n+1)/A014551(n+1)*A003665(n+1)` -/
def P11680497998433060249.Spec : Prop :=
  ∀ n, P11680497998433060249.a n = (A090590 (n + 1) : ℚ)

end A090590

/-! ## A090590.P16433599572665604144

`2*A000079(n)²*A002249(n+1)/A000079(n+1)`
-/

namespace A090590.P16433599572665604144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000079 n ^ 2 * A002249 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A090590.P16433599572665604144

namespace A090590

/-- `2*A000079(n)²*A002249(n+1)/A000079(n+1)` -/
def P16433599572665604144.Spec : Prop :=
  ∀ n, P16433599572665604144.a n = (A090590 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16433599572665604144.correct : P16433599572665604144.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A090590] [A090590.P16433599572665604144.a, A090590.P17300259565815474088.a] [A000079, A000079.P10855139691139572931.a, A002249, A002249.P8449786654288110356.a]

end A090590

/-! ## A090590.P725899575413377949

`A000079(2*n+1)*A002249(n+1)/A000079(n+1)`
-/

namespace A090590.P725899575413377949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n + 1) * A002249 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A090590.P725899575413377949

namespace A090590

/-- `A000079(2*n+1)*A002249(n+1)/A000079(n+1)` -/
def P725899575413377949.Spec : Prop :=
  ∀ n, P725899575413377949.a n = (A090590 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P725899575413377949.correct : P725899575413377949.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A090590] [A090590.P725899575413377949.a, A090590.P17300259565815474088.a] [A000079, A000079.P10855139691139572931.a, A002249, A002249.P8449786654288110356.a]

end A090590

/-!
# A090591: Expansion of g.f. 1/(1 - 2*x + 8*x^2).

The programs for A090591, the canonical program `A090591.P17985062745484125868` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090591 has offset 0).

The definition of A090591 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+8x^2))` (program `A090591.P17985062745484125868`, by `A090591.P17985062745484125868.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A090591.P17985062745484125868

`ogf(1/(1-2x+8x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090591

/-- `ogf(1/(1-2x+8x^2))` -/
def P17985062745484125868.Spec : Prop :=
  ∀ n, P17985062745484125868.a n = A090591 n

theorem P17985062745484125868.correct : P17985062745484125868.Spec := by
  intro n
  simp only [A090591]

end A090591

/-! ## A090591.P16377758992807948129

`2*a(n-1)-8*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A090591.P16377758992807948129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) - 8 * a (n - 2)

end

end A090591.P16377758992807948129

namespace A090591

/-- `2*a(n-1)-8*a(n-2)` -/
def P16377758992807948129.Spec : Prop :=
  ∀ n, P16377758992807948129.a n = A090591 n

/-- Found by the tactic `generating_function`. -/
theorem P16377758992807948129.correct : P16377758992807948129.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A090591, Nat.add_sub_cancel, A090591.P16377758992807948129.a, A090591.P17985062745484125868.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A090591

/-! ## A090591.P10336232750841603900

`∏[2-8/a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A090591.P10336232750841603900
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  2 - 8 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A090591.P10336232750841603900

namespace A090591

/-- `∏[2-8/a(n-1)]` -/
def P10336232750841603900.Spec : Prop :=
  ∀ n, P10336232750841603900.a n = (A090591 n : ℚ)

end A090591

/-! ## A090591.P14732815178005117594

`2*(a(n-1)-4*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A090591.P14732815178005117594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (a (n - 1) - 4 * a (n - 2))

end

end A090591.P14732815178005117594

namespace A090591

/-- `2*(a(n-1)-4*a(n-2))` -/
def P14732815178005117594.Spec : Prop :=
  ∀ n, P14732815178005117594.a n = A090591 n

/-- Found by the tactic `generating_function`. -/
theorem P14732815178005117594.correct : P14732815178005117594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A090591, Nat.add_sub_cancel, A090591.P14732815178005117594.a, A090591.P17985062745484125868.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A090591

/-! ## A090591.P4273329965481986674

`2^n*∑[A078020(n)]`
-/

namespace A090591.P4273329965481986674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A090591.P4273329965481986674

namespace A090591

/-- `2^n*∑[A078020(n)]` -/
def P4273329965481986674.Spec : Prop :=
  ∀ n, P4273329965481986674.a n = A090591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4273329965481986674.correct : P4273329965481986674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090591] [A090591.P4273329965481986674.f1, A090591.P4273329965481986674.a, A090591.P17985062745484125868.a] [A078020, A078020.P7054773901734507042.a]

end A090591

/-! ## A090591.P8056176811404512693

`2^n*A107920(n+1)`
-/

namespace A090591.P8056176811404512693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A107920 (n + 1)

end

end A090591.P8056176811404512693

namespace A090591

/-- `2^n*A107920(n+1)` -/
def P8056176811404512693.Spec : Prop :=
  ∀ n, P8056176811404512693.a n = A090591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8056176811404512693.correct : P8056176811404512693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090591] [A090591.P8056176811404512693.a, A090591.P17985062745484125868.a] [A107920, A107920.P1612071859933460530.a]

end A090591

/-! ## A090591.P8335574669429237781

`∑[A078020(n)]*A000079(n)`
-/

namespace A090591.P8335574669429237781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A090591.P8335574669429237781

namespace A090591

/-- `∑[A078020(n)]*A000079(n)` -/
def P8335574669429237781.Spec : Prop :=
  ∀ n, P8335574669429237781.a n = A090591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8335574669429237781.correct : P8335574669429237781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090591] [A090591.P8335574669429237781.f1, A090591.P8335574669429237781.a, A090591.P17985062745484125868.a] [A000079, A000079.P10855139691139572931.a, A078020, A078020.P7054773901734507042.a]

end A090591

/-! ## A090591.P8780683825560171841

`∑[A000079(n)/2*A002249(n)]`
-/

namespace A090591.P8780683825560171841
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / 2 * (A002249 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090591.P8780683825560171841

namespace A090591

/-- `∑[A000079(n)/2*A002249(n)]` -/
def P8780683825560171841.Spec : Prop :=
  ∀ n, P8780683825560171841.a n = (A090591 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8780683825560171841.correct : P8780683825560171841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090591] [A090591.P8780683825560171841.f1, A090591.P8780683825560171841.a, A090591.P17985062745484125868.a] [A000079, A000079.P10855139691139572931.a, A002249, A002249.P8449786654288110356.a]

end A090591

/-! ## A090591.P325510347855315825

`A014551(n)*A107920(n+1)-A001607(n+1)`
-/

namespace A090591.P325510347855315825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014551 n * A107920 (n + 1) - A001607 (n + 1)

end

end A090591.P325510347855315825

namespace A090591

/-- `A014551(n)*A107920(n+1)-A001607(n+1)` -/
def P325510347855315825.Spec : Prop :=
  ∀ n, P325510347855315825.a n = A090591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P325510347855315825.correct : P325510347855315825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090591] [A090591.P325510347855315825.a, A090591.P17985062745484125868.a] [A001607, A001607.P10841151072452066061.a, A014551, A014551.P15201545406723710920.a, A107920, A107920.P1612071859933460530.a]

end A090591

/-! ## A090591.P13524697450164073959

`A090590(n)+a(n-1)` with `a(0)=1`
-/

namespace A090591.P13524697450164073959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A090590 n + a (n - 1)

end

end A090591.P13524697450164073959

namespace A090591

/-- `A090590(n)+a(n-1)` -/
def P13524697450164073959.Spec : Prop :=
  ∀ n, P13524697450164073959.a n = A090591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13524697450164073959.correct : P13524697450164073959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090591] [A090591.P13524697450164073959.a, A090591.P17985062745484125868.a] [A090590, A090590.P17300259565815474088.a]

end A090591

/-! ## A090591.P13633370853506823527

`2*A000079(n)²*A107920(n+1)/A000079(n+1)`
-/

namespace A090591.P13633370853506823527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000079 n ^ 2 * A107920 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A090591.P13633370853506823527

namespace A090591

/-- `2*A000079(n)²*A107920(n+1)/A000079(n+1)` -/
def P13633370853506823527.Spec : Prop :=
  ∀ n, P13633370853506823527.a n = (A090591 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13633370853506823527.correct : P13633370853506823527.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A090591] [A090591.P13633370853506823527.a, A090591.P17985062745484125868.a] [A000079, A000079.P10855139691139572931.a, A107920, A107920.P1612071859933460530.a]

end A090591

/-! ## A090591.P13361812342258326129

`A000079(2*n+1)*A107920(n+1)/A000079(n+1)`
-/

namespace A090591.P13361812342258326129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n + 1) * A107920 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A090591.P13361812342258326129

namespace A090591

/-- `A000079(2*n+1)*A107920(n+1)/A000079(n+1)` -/
def P13361812342258326129.Spec : Prop :=
  ∀ n, P13361812342258326129.a n = (A090591 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13361812342258326129.correct : P13361812342258326129.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A090591] [A090591.P13361812342258326129.a, A090591.P17985062745484125868.a] [A000079, A000079.P10855139691139572931.a, A107920, A107920.P1612071859933460530.a]

end A090591

/-!
# A090592: (1,1) entry of powers of the orthogonal design shown below.

The programs for A090592, the canonical program `A090592.P17648775674649772599` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090592 has offset 1).

The definition of A090592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090592.P18224963474972200368

`ogf((1-7x)/(1-2x+7x^2))`
-/

namespace A090592.P18224963474972200368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -2, 7] n

end

end A090592.P18224963474972200368

namespace A090592

/-- `ogf((1-7x)/(1-2x+7x^2))` -/
def P18224963474972200368.Spec : Prop :=
  ∀ n, P18224963474972200368.a n = A090592 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18224963474972200368.correct : P18224963474972200368.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A090592, Nat.add_sub_cancel, A090592.P18224963474972200368.a, A090592.P17648775674649772599.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A090592

/-! ## A090592.P17648775674649772599

`2*a(n-1)-7*a(n-2)` with `a(0)=1, a(1)=-5`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090592

/-- `2*a(n-1)-7*a(n-2)` -/
def P17648775674649772599.Spec : Prop :=
  ∀ n, P17648775674649772599.a n = A090592 (n + 1)

theorem P17648775674649772599.correct : P17648775674649772599.Spec := by
  intro n
  simp only [A090592, Nat.add_sub_cancel]

end A090592

/-! ## A090592.P15497858048871316995

`∏[2-7/a(n-1)]` with `a(0)=1`
-/

namespace A090592.P15497858048871316995
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  2 - 7 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A090592.P15497858048871316995

namespace A090592

/-- `∏[2-7/a(n-1)]` -/
def P15497858048871316995.Spec : Prop :=
  ∀ n, P15497858048871316995.a n = (A090592 (n + 1) : ℚ)

end A090592

/-! ## A090592.P2907417884051384138

`Δ[ogf(1/(1-2x+7x^2))]`
-/

namespace A090592.P2907417884051384138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 7] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090592.P2907417884051384138

namespace A090592

/-- `Δ[ogf(1/(1-2x+7x^2))]` -/
def P2907417884051384138.Spec : Prop :=
  ∀ n, P2907417884051384138.a n = A090592 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2907417884051384138.correct : P2907417884051384138.Spec := by
  sequence_tactic Tactics.keepers_merged [A090592] [A090592.P2907417884051384138.f1, A090592.P2907417884051384138.a, A090592.P17648775674649772599.a] []

end A090592

/-! ## A090592.P7379484337929612577

`Δ[A089181(n+1)]`
-/

namespace A090592.P7379484337929612577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A090592.P7379484337929612577

namespace A090592

/-- `Δ[A089181(n+1)]` -/
def P7379484337929612577.Spec : Prop :=
  ∀ n, P7379484337929612577.a n = A090592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7379484337929612577.correct : P7379484337929612577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090592] [A090592.P7379484337929612577.f1, A090592.P7379484337929612577.a, A090592.P17648775674649772599.a] [A089181, A089181.P2863084793871956889.a]

end A090592

/-! ## A090592.P5804233280297428028

`A089181(n+2)-A089181(n+1)`
-/

namespace A090592.P5804233280297428028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089181 (n + 2) - A089181 (n + 1)

end

end A090592.P5804233280297428028

namespace A090592

/-- `A089181(n+2)-A089181(n+1)` -/
def P5804233280297428028.Spec : Prop :=
  ∀ n, P5804233280297428028.a n = A090592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5804233280297428028.correct : P5804233280297428028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A090592] [A090592.P5804233280297428028.a, A090592.P17648775674649772599.a] [A089181, A089181.P2863084793871956889.a]

end A090592

/-!
# A090593: Smallest prime with exactly n consecutive ones in the longest run of ones in its binary expansion.

The programs for A090593, there is no canonical definition to state claims against.
-/

/-! ## A090593.P9935519244310753235

`and(p?[2^n-1], p?[∑[2^n]+(-2)^n])`
-/

namespace A090593.P9935519244310753235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) + (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n))

end

end A090593.P9935519244310753235

/-! ## A090593.P6062045806677590299

`p?[A201914(n)^gcd(7, 1-n)]`
-/

namespace A090593.P6062045806677590299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201914 n ^ Int.gcd 7 (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A090593.P6062045806677590299

/-! ## A090593.P5381956501331023161

`A181351(A331217(n+1))`
-/

namespace A090593.P5381956501331023161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181351 (A331217 (n + 1)).toNat

end

end A090593.P5381956501331023161

/-!
# A090594: G.f. satisfies: A(x + x*A(-x)) = x + x*A(x).

The programs for A090594, there is no canonical definition to state claims against.
-/

/-! ## A090594.P14349664323120557768

`A069585(A107284(n))`
-/

namespace A090594.P14349664323120557768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069585 (A107284 n).toNat

end

end A090594.P14349664323120557768

/-! ## A090594.P11325026226299157561

`A253092(A149884(n))`
-/

namespace A090594.P11325026226299157561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253092 (A149884 n).toNat

end

end A090594.P11325026226299157561

/-! ## A090594.P4506849473609991593

`A081753(A126322(n)+A052905(n))`
-/

namespace A090594.P4506849473609991593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081753 (A126322 n + A052905 n).toNat

end

end A090594.P4506849473609991593

/-!
# A090595: Fourth column (k=3) of triangle A084938.

The programs for A090595, the canonical program `A090595.P5930496687027405093` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090595 has offset 0).

The definition of A090595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090595.P5930496687027405093

`∑{#}[n, A003149(#)*(n-#)!]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A090595

/-- `∑{#}[n, A003149(#)*(n-#)!]` -/
def P5930496687027405093.Spec : Prop :=
  ∀ n, P5930496687027405093.a n = A090595 n

theorem P5930496687027405093.correct : P5930496687027405093.Spec := by
  intro n
  simp only [A090595]

end A090595

/-! ## A090595.P12931617190571673815

`A084938(∑[n+3]+6)`
-/

namespace A090595.P12931617190571673815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A090595.P12931617190571673815

namespace A090595

/-- `A084938(∑[n+3]+6)` -/
def P12931617190571673815.Spec : Prop :=
  ∀ n, P12931617190571673815.a n = A090595 n

end A090595

/-! ## A090595.P15673706717416732443

`record[A084938(∑[abs(2-n)])]`
-/

namespace A090595.P15673706717416732443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (n : ℤ)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090595.P15673706717416732443

namespace A090595

/-- `record[A084938(∑[abs(2-n)])]` -/
def P15673706717416732443.Spec : Prop :=
  ∀ n, P15673706717416732443.a n = A090595 n

end A090595

/-! ## A090595.P5995882541057204011

`record[A084938(n+4)/A208907(n+2)]`
-/

namespace A090595.P5995882541057204011
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084938 (n + 4) : ℚ) / (A208907 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090595.P5995882541057204011

namespace A090595

/-- `record[A084938(n+4)/A208907(n+2)]` -/
def P5995882541057204011.Spec : Prop :=
  ∀ n, P5995882541057204011.a n = (A090595 n : ℚ)

end A090595

/-! ## A090595.P14685538777330100605

`record[A084938(n+4)/A130850(n)]`
-/

namespace A090595.P14685538777330100605
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084938 (n + 4) : ℚ) / (A130850 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090595.P14685538777330100605

namespace A090595

/-- `record[A084938(n+4)/A130850(n)]` -/
def P14685538777330100605.Spec : Prop :=
  ∀ n, P14685538777330100605.a n = (A090595 n : ℚ)

end A090595

/-! ## A090595.P11135399714916604117

`record[A084938(n+4)/A049352(n+1)]`
-/

namespace A090595.P11135399714916604117
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084938 (n + 4) : ℚ) / (A049352 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A090595.P11135399714916604117

namespace A090595

/-- `record[A084938(n+4)/A049352(n+1)]` -/
def P11135399714916604117.Spec : Prop :=
  ∀ n, P11135399714916604117.a n = (A090595 n : ℚ)

end A090595

/-!
# A090597: a(n) = - a(n-1) + 5(a(n-2) + a(n-3)) - 2(a(n-4) + a(n-5)) - 8(a(n-6) + a(n-7)).

The programs for A090597, the canonical program `A090597.P5152117482432165234` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090597 has offset 3).

The definition of A090597 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090597.P13399676075106895881

`ogf((x-x^3-2x^4-3x^5)/(1-x-3x^2+x^3+2x^5+4x^6))`
-/

namespace A090597.P13399676075106895881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1, -2, -3] [1, -1, -3, 1, 0, 2, 4] n

end

end A090597.P13399676075106895881

namespace A090597

/-- `ogf((x-x^3-2x^4-3x^5)/(1-x-3x^2+x^3+2x^5+4x^6))` -/
def P13399676075106895881.Spec : Prop :=
  ∀ n, P13399676075106895881.a n = A090597 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P13399676075106895881.correct : P13399676075106895881.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A090597, Nat.add_sub_cancel, A090597.P13399676075106895881.a, A090597.P5152117482432165234.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A090597

/-! ## A090597.P5152117482432165234

`a(n-1)+3*a(n-2)-a(n-3)-2*a(n-5)-4*a(n-6)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=3, a(5)=8`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090597

/-- `a(n-1)+3*a(n-2)-a(n-3)-2*a(n-5)-4*a(n-6)` -/
def P5152117482432165234.Spec : Prop :=
  ∀ n, P5152117482432165234.a n = A090597 (n + 3)

theorem P5152117482432165234.correct : P5152117482432165234.Spec := by
  intro n
  simp only [A090597, Nat.add_sub_cancel]

end A090597

/-! ## A090597.P5854349718404748244

`A005418(n+1)-A018240(n+3)`
-/

namespace A090597.P5854349718404748244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (n + 1) - A018240 (n + 3)

end

end A090597.P5854349718404748244

namespace A090597

/-- `A005418(n+1)-A018240(n+3)` -/
def P5854349718404748244.Spec : Prop :=
  ∀ n, P5854349718404748244.a n = A090597 (n + 3)

end A090597

/-! ## A090597.P10447834272050727757

`A056326(n+1)+1-A018240(n+3)`
-/

namespace A090597.P10447834272050727757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056326 (n + 1) + (1 - A018240 (n + 3))

end

end A090597.P10447834272050727757

namespace A090597

/-- `A056326(n+1)+1-A018240(n+3)` -/
def P10447834272050727757.Spec : Prop :=
  ∀ n, P10447834272050727757.a n = A090597 (n + 3)

end A090597

/-! ## A090597.P14999569938018369291

`(A001045(n)+A001045(A030451(n)))/2`
-/

namespace A090597.P14999569938018369291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001045 n + A001045 (A030451 n).toNat : ℚ) / 2

end

end A090597.P14999569938018369291

namespace A090597

/-- `(A001045(n)+A001045(A030451(n)))/2` -/
def P14999569938018369291.Spec : Prop :=
  ∀ n, P14999569938018369291.a n = (A090597 (n + 3) : ℚ)

end A090597

/-! ## A090597.P11167498390947417360

`A007148(n+1)-(A059053(n+1)+A018240(n+3))`
-/

namespace A090597.P11167498390947417360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007148 (n + 1) - (A059053 (n + 1) + A018240 (n + 3))

end

end A090597.P11167498390947417360

namespace A090597

/-- `A007148(n+1)-(A059053(n+1)+A018240(n+3))` -/
def P11167498390947417360.Spec : Prop :=
  ∀ n, P11167498390947417360.a n = A090597 (n + 3)

end A090597

/-! ## A090597.P11150573090891455005

`Δ[A290075(n+3)]-A018240(n+3)`
-/

namespace A090597.P11150573090891455005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290075 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A018240 (n + 3)

end

end A090597.P11150573090891455005

namespace A090597

/-- `Δ[A290075(n+3)]-A018240(n+3)` -/
def P11150573090891455005.Spec : Prop :=
  ∀ n, P11150573090891455005.a n = A090597 (n + 3)

end A090597

/-! ## A090597.P2597893000862792617

`(A018240(n+3)*A056326(n+1))%A005418(n+1)`
-/

namespace A090597.P2597893000862792617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018240 (n + 3) * A056326 (n + 1)) (A005418 (n + 1))

end

end A090597.P2597893000862792617

namespace A090597

/-- `(A018240(n+3)*A056326(n+1))%A005418(n+1)` -/
def P2597893000862792617.Spec : Prop :=
  ∀ n, P2597893000862792617.a n = A090597 (n + 3)

end A090597

/-! ## A090597.P128701905540762256

`A048645(A061925(n))-A018240(n+3)`
-/

namespace A090597.P128701905540762256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048645 (A061925 n).toNat - A018240 (n + 3)

end

end A090597.P128701905540762256

namespace A090597

/-- `A048645(A061925(n))-A018240(n+3)` -/
def P128701905540762256.Spec : Prop :=
  ∀ n, P128701905540762256.a n = A090597 (n + 3)

end A090597

/-!
# A090598: a(n) = 5^(n-1/2) * (2*n-1)!! * Integral_{x = 0..1/2} 1/(1+x^2)^(n + 1/2) dx.

The programs for A090598, there is no canonical definition to state claims against.
-/

/-! ## A090598.P11929286924421472724

`A000165(n)*A144635(n)`
-/

namespace A090598.P11929286924421472724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000165 n * A144635 n

end

end A090598.P11929286924421472724

/-! ## A090598.P6223655775495075225

`∏[A004277(n)]*A144635(n)`
-/

namespace A090598.P6223655775495075225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A144635 n

end

end A090598.P6223655775495075225

/-! ## A090598.P15502048121570119267

`A000165(n)*A100095(A103517(n))`
-/

namespace A090598.P15502048121570119267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000165 n * A100095 (A103517 n).toNat

end

end A090598.P15502048121570119267

/-!
# A090599: Number of n-element labeled commutative groupoids with an identity.

The programs for A090599, the canonical program `A090599.P13587446987281507227` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A090599 has offset 1).

The definition of A090599 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A090599.P13587446987281507227

`(n+1)^(1+C(n+1, 2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A090599

/-- `(n+1)^(1+C(n+1, 2))` -/
def P13587446987281507227.Spec : Prop :=
  ∀ n, (P13587446987281507227.a n : ℤ) = A090599 (n + 1)

theorem P13587446987281507227.correct : P13587446987281507227.Spec := by
  intro n
  simp only [A090599, Nat.add_sub_cancel]

end A090599

/-! ## A090599.P16723064276571817450

`(n+1)^(∑[n]+1)`
-/

namespace A090599.P16723064276571817450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A090599.P16723064276571817450

namespace A090599

/-- `(n+1)^(∑[n]+1)` -/
def P16723064276571817450.Spec : Prop :=
  ∀ n, (P16723064276571817450.a n : ℤ) = A090599 (n + 1)

end A090599

/-! ## A090599.P13522567945208218370

`(n+1)*∏{d}[2^n, (n+1)^log2(#)]`
-/

namespace A090599.P13522567945208218370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * (∏ d ∈ Nat.divisors (f1 n), (n + 1 : ℝ) ^ (Real.logb 2 (d : ℝ)))

end

end A090599.P13522567945208218370

namespace A090599

/-- `(n+1)*∏{d}[2^n, (n+1)^log2(#)]` -/
def P13522567945208218370.Spec : Prop :=
  ∀ n, P13522567945208218370.a n = (A090599 (n + 1) : ℝ)

end A090599

/-! ## A090599.P3629053792907027185

`(n+1)*(n+1)^floor(n*cosh(log(n+1)))`
-/

namespace A090599.P3629053792907027185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (n + 1 : ℚ) ^ (⌊(n : ℝ) * Real.cosh (Real.log (n + 1 : ℝ))⌋ : ℤ)

end

end A090599.P3629053792907027185

namespace A090599

/-- `(n+1)*(n+1)^floor(n*cosh(log(n+1)))` -/
def P3629053792907027185.Spec : Prop :=
  ∀ n, P3629053792907027185.a n = (A090599 (n + 1) : ℚ)

end A090599

/-! ## A090599.P16177860669593457919

`(n+1)*(n+1)^((n²+n)*cot(atan(2)))`
-/

namespace A090599.P16177860669593457919
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * (n + 1 : ℝ) ^ ((n ^ 2 + n : ℝ) * Real.cot (Real.arctan (2 : ℝ)))

end

end A090599.P16177860669593457919

namespace A090599

/-- `(n+1)*(n+1)^((n²+n)*cot(atan(2)))` -/
def P16177860669593457919.Spec : Prop :=
  ∀ n, P16177860669593457919.a n = (A090599 (n + 1) : ℝ)

end A090599

