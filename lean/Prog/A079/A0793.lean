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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A079300: a(n) = number of shortest addition chains ending in n.

The programs for A079300, there is no canonical definition to state claims against.
-/

/-! ## A079300.P7487114230264054716

`A079301(n+1)+A079302(n+1)`
-/

namespace A079300.P7487114230264054716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079301 (n + 1) + A079302 (n + 1)

end

end A079300.P7487114230264054716

/-! ## A079300.P4845227486925954170

`A079301(n+1)+A240668(n+1)%A147541(A213224(n+1))`
-/

namespace A079300.P4845227486925954170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079301 (n + 1) + Int.tmod (A240668 (n + 1)) (A147541 (A213224 (n + 1)).toNat)

end

end A079300.P4845227486925954170

/-! ## A079300.P498323334514144368

`A079301(n+1)+A014707(A022171(n))`
-/

namespace A079300.P498323334514144368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079301 (n + 1) + A014707 (A022171 n).toNat

end

end A079300.P498323334514144368

/-! ## A079300.P8257921286512725144

`A079301(n+1)+A038189(A217273(n+1))`
-/

namespace A079300.P8257921286512725144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079301 (n + 1) + A038189 (A217273 (n + 1)).toNat

end

end A079300.P8257921286512725144

/-! ## A079300.P4521158107445989741

`A225099(A301922(n+1))+A079301(n+1)`
-/

namespace A079300.P4521158107445989741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225099 (A301922 (n + 1)).toNat + A079301 (n + 1)

end

end A079300.P4521158107445989741

/-!
# A079301: a(n) = number of shortest addition chains for n that are Brauer chains.

The programs for A079301, there is no canonical definition to state claims against.
-/

/-! ## A079301.P2698116167587994055

`A079300(1+n)-A079302(n+1)`
-/

namespace A079301.P2698116167587994055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079300 (1 + n) - A079302 (n + 1)

end

end A079301.P2698116167587994055

/-! ## A079301.P11251420860655681730

`A079300(n+1)-A240668(n+1)%A147541(A213224(n+1))`
-/

namespace A079301.P11251420860655681730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079300 (n + 1) - Int.tmod (A240668 (n + 1)) (A147541 (A213224 (n + 1)).toNat)

end

end A079301.P11251420860655681730

/-! ## A079301.P3986742845181259940

`A003313(A003065(A079300(n+1)))+1`
-/

namespace A079301.P3986742845181259940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003313 (A003065 (A079300 (n + 1)).toNat).toNat + 1

end

end A079301.P3986742845181259940

/-! ## A079301.P12780836482426963484

`A079300(n+1)-A335460(A069606(n+1))`
-/

namespace A079301.P12780836482426963484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079300 (n + 1) - A335460 (A069606 (n + 1)).toNat

end

end A079301.P12780836482426963484

/-! ## A079301.P14730722513608008349

`A079300(n+1)+A008683(A237557(n+1))`
-/

namespace A079301.P14730722513608008349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079300 (n + 1) + A008683 (A237557 (n + 1)).toNat

end

end A079301.P14730722513608008349

/-!
# A079302: a(n) = number of shortest addition chains for n that are non-Brauer chains.

The programs for A079302, there is no canonical definition to state claims against.
-/

/-! ## A079302.P18001692602759636355

`A079300(n+1)-A079301(n+1)`
-/

namespace A079302.P18001692602759636355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079300 (n + 1) - A079301 (n + 1)

end

end A079302.P18001692602759636355

/-! ## A079302.P16541638339010249301

`A079300(A008611(3*n))%A079301(n+1)`
-/

namespace A079302.P16541638339010249301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079300 (A008611 (3 * n)).toNat) (A079301 (n + 1))

end

end A079302.P16541638339010249301

/-! ## A079302.P16757689202108246098

`A079300(A162319(∑[n+1]))%A079301(n+1)`
-/

namespace A079302.P16757689202108246098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079300 (A162319 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat) (A079301 (n + 1))

end

end A079302.P16757689202108246098

/-! ## A079302.P8664636854924461019

`A079300(A004736(∑[n]+1))%A079301(n+1)`
-/

namespace A079302.P8664636854924461019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079300 (A004736 (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat) (A079301 (n + 1))

end

end A079302.P8664636854924461019

/-!
# A079303: a(n) = ((p-1)!/(2*p^2)) * Sum_{j=1..p-1} 1/j where p is the n-th prime.

The programs for A079303, the canonical program `A079303.P16607349722935617848` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079303 has offset 3).

The definition of A079303 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079303.P16607349722935617848

`A000254(A000040(n+3)-1)/(2*A000040(n+3)²)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079303

/-- `A000254(A000040(n+3)-1)/(2*A000040(n+3)²)` -/
def P16607349722935617848.Spec : Prop :=
  ∀ n, P16607349722935617848.a n = (A079303 (n + 3) : ℚ)

end A079303

/-!
# A079304: Near twin primes of order 18: twin primes (p, p+2) such that p+18 and p+20 are primes.

The programs for A079304, there is no canonical definition to state claims against.
-/

/-! ## A079304.P16181284912857918643

`A140567(4*n+1)`
-/

namespace A079304.P16181284912857918643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140567 (4 * n + 1)

end

end A079304.P16181284912857918643

/-! ## A079304.P10568375031469762881

`A140567(A016825(n))-2`
-/

namespace A079304.P10568375031469762881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140567 (A016825 n).toNat - 2

end

end A079304.P10568375031469762881

/-! ## A079304.P3387405375267952224

`record[A140567(A133090(1+n))]`
-/

namespace A079304.P3387405375267952224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140567 (A133090 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079304.P3387405375267952224

/-! ## A079304.P5841803834775408740

`record[A140567(n+1)^A056594(n)]`
-/

namespace A079304.P5841803834775408740
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140567 (n + 1) : ℚ) ^ (A056594 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079304.P5841803834775408740

/-! ## A079304.P990374532465871301

`record[A140567(n+1)/A055975(n+1)]`
-/

namespace A079304.P990374532465871301
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140567 (n + 1) : ℚ) / (A055975 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079304.P990374532465871301

/-! ## A079304.P5490847862524876503

`p?[A140567(A133090(n+1))+A000035(n)]`
-/

namespace A079304.P5490847862524876503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140567 (A133090 (n + 1)).toNat + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079304.P5490847862524876503

/-! ## A079304.P2372966654576437145

`∩[A153418(n+1)-2, A153418(n+1)]`
-/

namespace A079304.P2372966654576437145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153418 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153418 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079304.P2372966654576437145

/-!
# A079306: Number of n-node labeled mating graphs whose complements are connected.

The programs for A079306, there is no canonical definition to state claims against.
-/

/-! ## A079306.P9213307670616419220

`A054429(n²*a(n-1)+1)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A079306.P9213307670616419220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  A054429 ((n ^ 2 : ℤ) * a (n - 1) + 1).toNat

end

end A079306.P9213307670616419220

/-!
# A079309: a(n) = C(1,1) + C(3,2) + C(5,3) + ... + C(2*n-1,n).

The programs for A079309, the canonical program `A079309.P2928815747845907027` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079309 has offset 1).

The definition of A079309 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066796, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A079309.P12276816313337068828

`A024718(n+1)-1`
-/

namespace A079309.P12276816313337068828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024718 (n + 1) - 1

end

end A079309.P12276816313337068828

namespace A079309

/-- `A024718(n+1)-1` -/
def P12276816313337068828.Spec : Prop :=
  ∀ n, P12276816313337068828.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P2928815747845907027

`A066796(n+1)/2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A079309

/-- `A066796(n+1)/2` -/
def P2928815747845907027.Spec : Prop :=
  ∀ n, P2928815747845907027.a n = (A079309 (n + 1) : ℚ)

end A079309

/-! ## A079309.P10469737921934648439

`∑{#}[floor(n/2), (-1)^#*C(2*n+2-#, n-2*#)]`
-/

namespace A079309.P10469737921934648439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose ((2 * n + 2 : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (2 * k : ℤ)).toNat : ℤ)

end

end A079309.P10469737921934648439

namespace A079309

/-- `∑{#}[floor(n/2), (-1)^#*C(2*n+2-#, n-2*#)]` -/
def P10469737921934648439.Spec : Prop :=
  ∀ n, P10469737921934648439.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P16877718576234722633

`A361801(2*(n+1))`
-/

namespace A079309.P16877718576234722633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361801 (2 * (n + 1))

end

end A079309.P16877718576234722633

namespace A079309

/-- `A361801(2*(n+1))` -/
def P16877718576234722633.Spec : Prop :=
  ∀ n, P16877718576234722633.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P1104381898316668898

`∑[∏[4-2/(n+1)]/2]`
-/

namespace A079309.P1104381898316668898
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f2 j) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079309.P1104381898316668898

namespace A079309

/-- `∑[∏[4-2/(n+1)]/2]` -/
def P1104381898316668898.Spec : Prop :=
  ∀ n, P1104381898316668898.a n = (A079309 (n + 1) : ℚ)

end A079309

/-! ## A079309.P10015538398328704929

`∑[(4-n/∑[n])*a(n-1)]` with `a(0)=1`
-/

namespace A079309.P10015538398328704929
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - (n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079309.P10015538398328704929

namespace A079309

/-- `∑[(4-n/∑[n])*a(n-1)]` -/
def P10015538398328704929.Spec : Prop :=
  ∀ n, P10015538398328704929.a n = (A079309 (n + 1) : ℚ)

end A079309

/-! ## A079309.P11274771632962889148

`a(n-1)+∏[4-2/(n+1)]/2` with `a(0)=1`
-/

namespace A079309.P11274771632962889148
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∏ j ∈ Finset.range (n + 1), f1 j) / 2

end

end A079309.P11274771632962889148

namespace A079309

/-- `a(n-1)+∏[4-2/(n+1)]/2` -/
def P11274771632962889148.Spec : Prop :=
  ∀ n, P11274771632962889148.a n = (A079309 (n + 1) : ℚ)

end A079309

/-! ## A079309.P12157916640485703200

`ceil(A054114(n)/2)`
-/

namespace A079309.P12157916640485703200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A054114 n : ℚ) / 2⌉

end

end A079309.P12157916640485703200

namespace A079309

/-- `ceil(A054114(n)/2)` -/
def P12157916640485703200.Spec : Prop :=
  ∀ n, P12157916640485703200.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P13978043140354318236

`Δ[A143954(n+1)]`
-/

namespace A079309.P13978043140354318236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143954 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079309.P13978043140354318236

namespace A079309

/-- `Δ[A143954(n+1)]` -/
def P13978043140354318236.Spec : Prop :=
  ∀ n, P13978043140354318236.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P8909044662041726922

`A174783(2*(n+1))`
-/

namespace A079309.P8909044662041726922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174783 (2 * (n + 1))

end

end A079309.P8909044662041726922

namespace A079309

/-- `A174783(2*(n+1))` -/
def P8909044662041726922.Spec : Prop :=
  ∀ n, P8909044662041726922.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P2731854871059582293

`A191790(2*(n+1))`
-/

namespace A079309.P2731854871059582293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 (2 * (n + 1))

end

end A079309.P2731854871059582293

namespace A079309

/-- `A191790(2*(n+1))` -/
def P2731854871059582293.Spec : Prop :=
  ∀ n, P2731854871059582293.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P6578715728879017289

`A332754(2*n+3)`
-/

namespace A079309.P6578715728879017289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332754 (2 * n + 3)

end

end A079309.P6578715728879017289

namespace A079309

/-- `A332754(2*n+3)` -/
def P6578715728879017289.Spec : Prop :=
  ∀ n, P6578715728879017289.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P5508705939549884297

`Δ[∑[A024718(n)]-n]`
-/

namespace A079309.P5508705939549884297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024718 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079309.P5508705939549884297

namespace A079309

/-- `Δ[∑[A024718(n)]-n]` -/
def P5508705939549884297.Spec : Prop :=
  ∀ n, P5508705939549884297.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P7652697526046514039

`floor(A006134(n+1)/2)`
-/

namespace A079309.P7652697526046514039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006134 (n + 1) : ℚ) / 2⌋

end

end A079309.P7652697526046514039

namespace A079309

/-- `floor(A006134(n+1)/2)` -/
def P7652697526046514039.Spec : Prop :=
  ∀ n, P7652697526046514039.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P10320099269139494165

`∑[A000984(n+1)]/2`
-/

namespace A079309.P10320099269139494165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A079309.P10320099269139494165

namespace A079309

/-- `∑[A000984(n+1)]/2` -/
def P10320099269139494165.Spec : Prop :=
  ∀ n, P10320099269139494165.a n = (A079309 (n + 1) : ℚ)

end A079309

/-! ## A079309.P14426408621105392674

`∑[2*A001700(n)]/2`
-/

namespace A079309.P14426408621105392674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001700 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A079309.P14426408621105392674

namespace A079309

/-- `∑[2*A001700(n)]/2` -/
def P14426408621105392674.Spec : Prop :=
  ∀ n, P14426408621105392674.a n = (A079309 (n + 1) : ℚ)

end A079309

/-! ## A079309.P7040902232073379248

`∑[A112849(n+1)]-n`
-/

namespace A079309.P7040902232073379248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079309.P7040902232073379248

namespace A079309

/-- `∑[A112849(n+1)]-n` -/
def P7040902232073379248.Spec : Prop :=
  ∀ n, P7040902232073379248.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P9012386268488097639

`∑{#}[n, C(n, #)*A225034(#)]`
-/

namespace A079309.P9012386268488097639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A225034 k

end

end A079309.P9012386268488097639

namespace A079309

/-- `∑{#}[n, C(n, #)*A225034(#)]` -/
def P9012386268488097639.Spec : Prop :=
  ∀ n, P9012386268488097639.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P14300062197103845269

`A054113(n)-A014138(n)`
-/

namespace A079309.P14300062197103845269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054113 n - A014138 n

end

end A079309.P14300062197103845269

namespace A079309

/-- `A054113(n)-A014138(n)` -/
def P14300062197103845269.Spec : Prop :=
  ∀ n, P14300062197103845269.a n = A079309 (n + 1)

end A079309

/-! ## A079309.P132233520497797898

`A274104(n)-A006134(n)`
-/

namespace A079309.P132233520497797898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274104 n - A006134 n

end

end A079309.P132233520497797898

namespace A079309

/-- `A274104(n)-A006134(n)` -/
def P132233520497797898.Spec : Prop :=
  ∀ n, P132233520497797898.a n = A079309 (n + 1)

end A079309

/-!
# A079310: Numbers k such that (6*phi(k)-1, 6*phi(k)+1) is a twin prime pair, where phi is Euler's totient function (A000010).

The programs for A079310, there is no canonical definition to state claims against.
-/

/-! ## A079310.P18048887245316857368

`eq[1, A182481(A000010(n+1))]+1`
-/

namespace A079310.P18048887245316857368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182481 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079310.P18048887245316857368

/-! ## A079310.P9524688321364817854

`record[A000027(n+1)/A135023(A000010(n+1))]`
-/

namespace A079310.P9524688321364817854
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A135023 (A000010 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079310.P9524688321364817854

/-! ## A079310.P11733334195552139556

`eq[1, A135023(A225530(n+1))]+1`
-/

namespace A079310.P11733334195552139556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135023 (A225530 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079310.P11733334195552139556

/-! ## A079310.P11024675242999079358

`eq[A054977(n), A135023(A225530(n))]`
-/

namespace A079310.P11024675242999079358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135023 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079310.P11024675242999079358

/-! ## A079310.P6170875933326000110

`eq[A057427(n), A135023(A225530(n))]`
-/

namespace A079310.P6170875933326000110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135023 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079310.P6170875933326000110

/-! ## A079310.P9707743325297038489

`eq[A000038(n)!, A135023(A225530(n))]`
-/

namespace A079310.P9707743325297038489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000038 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135023 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079310.P9707743325297038489

/-! ## A079310.P13638073806920946049

`eq[1, A135023(A225530(n))+A000007(n)]`
-/

namespace A079310.P13638073806920946049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135023 (A225530 n).toNat + A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079310.P13638073806920946049

/-! ## A079310.P5975350927452278674

`eq[A019425(2*n), A135023(A225530(n))]`
-/

namespace A079310.P5975350927452278674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135023 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079310.P5975350927452278674

/-!
# A079311: Integer part of length of diagonal of integral rectangle with area n and smallest semiperimeter.

The programs for A079311, there is no canonical definition to state claims against.
-/

/-! ## A079311.P8161616051273036689

`floor(sqrt(A033676(n+1)²+A033677(n+1)²))`
-/

namespace A079311.P8161616051273036689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A033676 (n + 1) ^ 2 + A033677 (n + 1) ^ 2)

end

end A079311.P8161616051273036689

/-! ## A079311.P8301629500383051610

`floor(sqrt(A323728(1+n)))`
-/

namespace A079311.P8301629500383051610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A323728 (1 + n))

end

end A079311.P8301629500383051610

/-! ## A079311.P13089228654584201117

`floor(sqrt(A162348(2*n+1)²+A162348(2*(n+1))²))`
-/

namespace A079311.P13089228654584201117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A162348 (2 * n + 1) ^ 2 + A162348 (2 * (n + 1)) ^ 2)

end

end A079311.P13089228654584201117

/-! ## A079311.P3922678462576112044

`A000196(A323728(n+1))`
-/

namespace A079311.P3922678462576112044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A323728 (n + 1)).toNat

end

end A079311.P3922678462576112044

/-! ## A079311.P13697755508811595411

`A003059(A323728(n+1)+1)-1`
-/

namespace A079311.P13697755508811595411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A323728 (n + 1) + 1).toNat - 1

end

end A079311.P13697755508811595411

/-!
# A079312: a(n) = 4 * A079137(n).

The programs for A079312, there is no canonical definition to state claims against.
-/

/-! ## A079312.P16535830692046837316

`4*A079137(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A079312.P16535830692046837316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A079137 (n + 1)

end

end A079312.P16535830692046837316

/-! ## A079312.P16311682335315756267

`2*A123935(1+n)`
-/

namespace A079312.P16311682335315756267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123935 (1 + n)

end

end A079312.P16311682335315756267

/-! ## A079312.P3224610615031085092

`8*A123936(1+n)`
-/

namespace A079312.P3224610615031085092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A123936 (1 + n)

end

end A079312.P3224610615031085092

/-! ## A079312.P5572747170754668628

`Δ[4*∑[A079137(A028310(n))]]`
-/

namespace A079312.P5572747170754668628
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079137 (A028310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079312.P5572747170754668628

/-! ## A079312.P12674321104000004400

`A123935(n+1)+A123935(1+n)`
-/

namespace A079312.P12674321104000004400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123935 (n + 1) + A123935 (1 + n)

end

end A079312.P12674321104000004400

/-!
# A079313: a(n) is taken to be the smallest positive integer not already present which is consistent with the condition "n is a member of the sequence if and only if a(n) is odd".

The programs for A079313, the canonical program `A079313.P922697603707045403` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079313 has offset 1).

The definition of A079313 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079313.P922697603707045403

`ogf((1+3x+5x^2+2x^3+5x^4+2x^5-x^6+7x^7-x^9+2x^10-3x^11)/(1-2x^4+x^8))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079313

/-- `ogf((1+3x+5x^2+2x^3+5x^4+2x^5-x^6+7x^7-x^9+2x^10-3x^11)/(1-2x^4+x^8))` -/
def P922697603707045403.Spec : Prop :=
  ∀ n, P922697603707045403.a n = A079313 (n + 1)

theorem P922697603707045403.correct : P922697603707045403.Spec := by
  intro n
  simp only [A079313, Nat.add_sub_cancel]

end A079313

/-! ## A079313.P109589639268992662

`A080032(n)+1`
-/

namespace A079313.P109589639268992662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080032 n + 1

end

end A079313.P109589639268992662

namespace A079313

/-- `A080032(n)+1` -/
def P109589639268992662.Spec : Prop :=
  ∀ n, P109589639268992662.a n = A079313 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P109589639268992662.correct : P109589639268992662.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079313, Nat.add_sub_cancel, A079313.P109589639268992662.a, A079313.P922697603707045403.a, A080032, A080032.P7814379876652041634.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 3, 5, 2, 5, 2, -1, 7, 0, -1, 2, -3] [1, 0, 0, 0, -2, 0, 0, 0, 1] [1] [1, 0, 0, 0, -2, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 2, 4, 1, 6, 3, 0, 8, 0, -1, 2, -3] [1, 0, 0, 0, -2, 0, 0, 0, 1] [1] [1, 0, 0, 0, -2, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A079313

/-! ## A079313.P6933737168279796161

`A328399(2*A080032(n))`
-/

namespace A079313.P6933737168279796161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (2 * A080032 n).toNat

end

end A079313.P6933737168279796161

namespace A079313

/-- `A328399(2*A080032(n))` -/
def P6933737168279796161.Spec : Prop :=
  ∀ n, P6933737168279796161.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P12169671774992154234

`A008619(2*A080032(n))`
-/

namespace A079313.P12169671774992154234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A080032 n).toNat

end

end A079313.P12169671774992154234

namespace A079313

/-- `A008619(2*A080032(n))` -/
def P12169671774992154234.Spec : Prop :=
  ∀ n, P12169671774992154234.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P1827152406440437584

`A052938(2*A080032(n))`
-/

namespace A079313.P1827152406440437584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (2 * A080032 n).toNat

end

end A079313.P1827152406440437584

namespace A079313

/-- `A052938(2*A080032(n))` -/
def P1827152406440437584.Spec : Prop :=
  ∀ n, P1827152406440437584.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P3385430023418010844

`A028242(2*A080032(n))`
-/

namespace A079313.P3385430023418010844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A080032 n).toNat

end

end A079313.P3385430023418010844

namespace A079313

/-- `A028242(2*A080032(n))` -/
def P3385430023418010844.Spec : Prop :=
  ∀ n, P3385430023418010844.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P1132725652518999086

`A080513(2*A080032(n))`
-/

namespace A079313.P1132725652518999086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (2 * A080032 n).toNat

end

end A079313.P1132725652518999086

namespace A079313

/-- `A080513(2*A080032(n))` -/
def P1132725652518999086.Spec : Prop :=
  ∀ n, P1132725652518999086.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P15900863119619514196

`A110514(2*A080032(n))`
-/

namespace A079313.P15900863119619514196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 (2 * A080032 n).toNat

end

end A079313.P15900863119619514196

namespace A079313

/-- `A110514(2*A080032(n))` -/
def P15900863119619514196.Spec : Prop :=
  ∀ n, P15900863119619514196.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P4457157662475298051

`A008611(3*A080032(n))`
-/

namespace A079313.P4457157662475298051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A080032 n).toNat

end

end A079313.P4457157662475298051

namespace A079313

/-- `A008611(3*A080032(n))` -/
def P4457157662475298051.Spec : Prop :=
  ∀ n, P4457157662475298051.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P15429484843164054857

`A008620(3*A080032(n))`
-/

namespace A079313.P15429484843164054857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A080032 n).toNat

end

end A079313.P15429484843164054857

namespace A079313

/-- `A008620(3*A080032(n))` -/
def P15429484843164054857.Spec : Prop :=
  ∀ n, P15429484843164054857.a n = A079313 (n + 1)

end A079313

/-! ## A079313.P9713367411536312813

`A008621(4*A080032(n))`
-/

namespace A079313.P9713367411536312813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * A080032 n).toNat

end

end A079313.P9713367411536312813

namespace A079313

/-- `A008621(4*A080032(n))` -/
def P9713367411536312813.Spec : Prop :=
  ∀ n, P9713367411536312813.a n = A079313 (n + 1)

end A079313

/-!
# A079314: Number of first-quadrant cells (including the two boundaries) born at stage n of the Holladay-Ulam cellular automaton.

The programs for A079314, the canonical program `A079314.P11771377517660270647` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079314 has offset 0).

The definition of A079314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079314.P11771377517660270647

`lcm(2, 2-3*a(and(n, n-1)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079314

/-- `lcm(2, 2-3*a(and(n, n-1)))` -/
def P11771377517660270647.Spec : Prop :=
  ∀ n, (P11771377517660270647.a n : ℤ) = A079314 n

theorem P11771377517660270647.correct : P11771377517660270647.Spec := by
  intro n
  simp only [A079314]

end A079314

/-! ## A079314.P14397828281119630007

`ceil(3/acot(a(and(n, n-1))-1))` with `a(0)=1`
-/

namespace A079314.P14397828281119630007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈3 / SequenceMachineLib.acot (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat - 1 : ℝ)⌉

end

end A079314.P14397828281119630007

namespace A079314

/-- `ceil(3/acot(a(and(n, n-1))-1))` -/
def P14397828281119630007.Spec : Prop :=
  ∀ n, P14397828281119630007.a n = A079314 n

end A079314

/-! ## A079314.P17900566004661980855

`and(3*a(and(n, n-1))-1, -2)` with `a(0)=1`
-/

namespace A079314.P17900566004661980855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (3 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat - 1) (-2)

end

end A079314.P17900566004661980855

namespace A079314

/-- `and(3*a(and(n, n-1))-1, -2)` -/
def P17900566004661980855.Spec : Prop :=
  ∀ n, P17900566004661980855.a n = A079314 n

end A079314

/-! ## A079314.P13273263405095492360

`ceil(A151712(n)/3)`
-/

namespace A079314.P13273263405095492360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A151712 n : ℚ) / 3⌉

end

end A079314.P13273263405095492360

namespace A079314

/-- `ceil(A151712(n)/3)` -/
def P13273263405095492360.Spec : Prop :=
  ∀ n, P13273263405095492360.a n = A079314 n

end A079314

/-! ## A079314.P11659748057627942336

`ceil(2*A162784(n)/3)`
-/

namespace A079314.P11659748057627942336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((A162784 n : ℚ) / 3)⌉

end

end A079314.P11659748057627942336

namespace A079314

/-- `ceil(2*A162784(n)/3)` -/
def P11659748057627942336.Spec : Prop :=
  ∀ n, P11659748057627942336.a n = A079314 n

end A079314

/-! ## A079314.P1768418792452130873

`A094388(A000120(n))`
-/

namespace A079314.P1768418792452130873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 (A000120 n).toNat

end

end A079314.P1768418792452130873

namespace A079314

/-- `A094388(A000120(n))` -/
def P1768418792452130873.Spec : Prop :=
  ∀ n, P1768418792452130873.a n = A079314 n

end A079314

/-! ## A079314.P15090899728870771077

`A040000(n)*A079318(n)`
-/

namespace A079314.P15090899728870771077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A079318 n

end

end A079314.P15090899728870771077

namespace A079314

/-- `A040000(n)*A079318(n)` -/
def P15090899728870771077.Spec : Prop :=
  ∀ n, P15090899728870771077.a n = A079314 n

end A079314

/-! ## A079314.P9757487072229167299

`A162784(n)+1-A079318(n)`
-/

namespace A079314.P9757487072229167299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162784 n + (1 - A079318 n)

end

end A079314.P9757487072229167299

namespace A079314

/-- `A162784(n)+1-A079318(n)` -/
def P9757487072229167299.Spec : Prop :=
  ∀ n, P9757487072229167299.a n = A079314 n

end A079314

/-! ## A079314.P9153906810711146611

`A125292(A001316(n))`
-/

namespace A079314.P9153906810711146611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125292 (A001316 n).toNat

end

end A079314.P9153906810711146611

namespace A079314

/-- `A125292(A001316(n))` -/
def P9153906810711146611.Spec : Prop :=
  ∀ n, P9153906810711146611.a n = A079314 n

end A079314

/-! ## A079314.P9705875166821976912

`(A183061(n+1)+1)/2`
-/

namespace A079314.P9705875166821976912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183061 (n + 1) + 1 : ℚ) / 2

end

end A079314.P9705875166821976912

namespace A079314

/-- `(A183061(n+1)+1)/2` -/
def P9705875166821976912.Spec : Prop :=
  ∀ n, P9705875166821976912.a n = (A079314 n : ℚ)

end A079314

/-! ## A079314.P16728647119661475797

`ceil(Δ[A183060(n)/2])`
-/

namespace A079314.P16728647119661475797
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183060 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A079314.P16728647119661475797

namespace A079314

/-- `ceil(Δ[A183060(n)/2])` -/
def P16728647119661475797.Spec : Prop :=
  ∀ n, P16728647119661475797.a n = A079314 n

end A079314

/-! ## A079314.P11969250556059798116

`A047235(a(and(n, n-1)))` with `a(0)=1`
-/

namespace A079314.P11969250556059798116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A047235 (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat).toNat

end

end A079314.P11969250556059798116

namespace A079314

/-- `A047235(a(and(n, n-1)))` -/
def P11969250556059798116.Spec : Prop :=
  ∀ n, P11969250556059798116.a n = A079314 n

end A079314

/-! ## A079314.P17265886244169940136

`A003417(A162784(n))`
-/

namespace A079314.P17265886244169940136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003417 (A162784 n).toNat

end

end A079314.P17265886244169940136

namespace A079314

/-- `A003417(A162784(n))` -/
def P17265886244169940136.Spec : Prop :=
  ∀ n, P17265886244169940136.a n = A079314 n

end A079314

/-! ## A079314.P15674753900150244362

`A004523(A162784(n)+1)`
-/

namespace A079314.P15674753900150244362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A162784 n + 1).toNat

end

end A079314.P15674753900150244362

namespace A079314

/-- `A004523(A162784(n)+1)` -/
def P15674753900150244362.Spec : Prop :=
  ∀ n, P15674753900150244362.a n = A079314 n

end A079314

/-! ## A079314.P12453873506188734657

`A009947(A162784(n)+1)`
-/

namespace A079314.P12453873506188734657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009947 (A162784 n + 1).toNat

end

end A079314.P12453873506188734657

namespace A079314

/-- `A009947(A162784(n)+1)` -/
def P12453873506188734657.Spec : Prop :=
  ∀ n, P12453873506188734657.a n = A079314 n

end A079314

/-! ## A079314.P1226429928354780301

`A026183(A162784(2*n))`
-/

namespace A079314.P1226429928354780301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026183 (A162784 (2 * n)).toNat

end

end A079314.P1226429928354780301

namespace A079314

/-- `A026183(A162784(2*n))` -/
def P1226429928354780301.Spec : Prop :=
  ∀ n, P1226429928354780301.a n = A079314 n

end A079314

/-! ## A079314.P6476054548978754179

`A352502(A140429(A000523(A001316(2*n))))`
-/

namespace A079314.P6476054548978754179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352502 (A140429 (A000523 (A001316 (2 * n)).toNat).toNat).toNat

end

end A079314.P6476054548978754179

namespace A079314

/-- `A352502(A140429(A000523(A001316(2*n))))` -/
def P6476054548978754179.Spec : Prop :=
  ∀ n, P6476054548978754179.a n = A079314 n

end A079314

/-! ## A079314.P6337619476695078498

`A268674(A176893(n))`
-/

namespace A079314.P6337619476695078498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (A176893 n).toNat

end

end A079314.P6337619476695078498

namespace A079314

/-- `A268674(A176893(n))` -/
def P6337619476695078498.Spec : Prop :=
  ∀ n, P6337619476695078498.a n = A079314 n

end A079314

/-! ## A079314.P13603429006256132998

`A007897(A048883(n))`
-/

namespace A079314.P13603429006256132998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007897 (A048883 n).toNat

end

end A079314.P13603429006256132998

namespace A079314

/-- `A007897(A048883(n))` -/
def P13603429006256132998.Spec : Prop :=
  ∀ n, P13603429006256132998.a n = A079314 n

end A079314

/-! ## A079314.P7684027144514994166

`A008620(A151712(n))`
-/

namespace A079314.P7684027144514994166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A151712 n).toNat

end

end A079314.P7684027144514994166

namespace A079314

/-- `A008620(A151712(n))` -/
def P7684027144514994166.Spec : Prop :=
  ∀ n, P7684027144514994166.a n = A079314 n

end A079314

/-!
# A079315: Number of cells that change from OFF to ON at stage n of the cellular automaton described in A079317.

The programs for A079315, the canonical program `A079315.P17008954990513052788` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079315 has offset 0).

The definition of A079315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1468 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079315.P17008954990513052788

`∑[A151921(n)]-A147562(A004526(n))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A079315

/-- `∑[A151921(n)]-A147562(A004526(n))` -/
def P17008954990513052788.Spec : Prop :=
  ∀ n, P17008954990513052788.a n = A079315 n

theorem P17008954990513052788.correct : P17008954990513052788.Spec := by
  intro n
  simp only [A079315]

end A079315

/-! ## A079315.P6275841943578959343

`A151886(∑[A057711(n)])`
-/

namespace A079315.P6275841943578959343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151886 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A079315.P6275841943578959343

namespace A079315

/-- `A151886(∑[A057711(n)])` -/
def P6275841943578959343.Spec : Prop :=
  ∀ n, P6275841943578959343.a n = A079315 n

end A079315

/-!
# A079316: Number of first-quadrant cells (including the two boundaries) that are ON at stage n of the cellular automaton described in A079317.

The programs for A079316, the canonical program `A079316.P891099002037030476` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079316 has offset 0).

The definition of A079316 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4406 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079316.P891099002037030476

`A079314(n)+a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079316

/-- `A079314(n)+a(n-2)` -/
def P891099002037030476.Spec : Prop :=
  ∀ n, P891099002037030476.a n = A079316 n

theorem P891099002037030476.correct : P891099002037030476.Spec := by
  intro n
  simp only [A079316]

end A079316

/-! ## A079316.P6669144780738606967

`A151922(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A079316.P6669144780738606967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A151922 n + (1 - a (n - 1))

end

end A079316.P6669144780738606967

namespace A079316

/-- `A151922(n)+1-a(n-1)` -/
def P6669144780738606967.Spec : Prop :=
  ∀ n, P6669144780738606967.a n = A079316 n

end A079316

/-! ## A079316.P14940672378147260608

`a(n-2)+2*A079318(n)` with `a(0)=1, a(1)=3`
-/

namespace A079316.P14940672378147260608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 2 * A079318 n

end

end A079316.P14940672378147260608

namespace A079316

/-- `a(n-2)+2*A079318(n)` -/
def P14940672378147260608.Spec : Prop :=
  ∀ n, P14940672378147260608.a n = A079316 n

end A079316

/-! ## A079316.P13478770938710673419

`ceil(∑[(A151921(n+1)/2+1)/2])`
-/

namespace A079316.P13478770938710673419
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A151921 (n + 1) : ℚ) / 2 + 1) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A079316.P13478770938710673419

namespace A079316

/-- `ceil(∑[(A151921(n+1)/2+1)/2])` -/
def P13478770938710673419.Spec : Prop :=
  ∀ n, P13478770938710673419.a n = A079316 n

end A079316

/-! ## A079316.P2817075454976106604

`A110657(A079317(n))+ceil(n/2)`
-/

namespace A079316.P2817075454976106604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110657 (A079317 n).toNat + ⌈(n : ℚ) / 2⌉

end

end A079316.P2817075454976106604

namespace A079316

/-- `A110657(A079317(n))+ceil(n/2)` -/
def P2817075454976106604.Spec : Prop :=
  ∀ n, P2817075454976106604.a n = A079316 n

end A079316

/-! ## A079316.P4404041115562896284

`A008619(A008619(A079317(n))+n)`
-/

namespace A079316.P4404041115562896284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A008619 (A079317 n).toNat + (n : ℤ)).toNat

end

end A079316.P4404041115562896284

namespace A079316

/-- `A008619(A008619(A079317(n))+n)` -/
def P4404041115562896284.Spec : Prop :=
  ∀ n, P4404041115562896284.a n = A079316 n

end A079316

/-! ## A079316.P1631248176248801571

`A008621(A079317(n)+2*n+1)`
-/

namespace A079316.P1631248176248801571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A079317 n + (2 * n + 1 : ℤ)).toNat

end

end A079316.P1631248176248801571

namespace A079316

/-- `A008621(A079317(n)+2*n+1)` -/
def P1631248176248801571.Spec : Prop :=
  ∀ n, P1631248176248801571.a n = A079316 n

end A079316

/-! ## A079316.P5317279099158416537

`A008624(A079317(n)+2*n+1)`
-/

namespace A079316.P5317279099158416537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A079317 n + (2 * n + 1 : ℤ)).toNat

end

end A079316.P5317279099158416537

namespace A079316

/-- `A008624(A079317(n)+2*n+1)` -/
def P5317279099158416537.Spec : Prop :=
  ∀ n, P5317279099158416537.a n = A079316 n

end A079316

/-! ## A079316.P16428660980189823361

`A110655(A079317(n)+2*(n+1))`
-/

namespace A079316.P16428660980189823361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A079317 n + (2 * (n + 1) : ℤ)).toNat

end

end A079316.P16428660980189823361

namespace A079316

/-- `A110655(A079317(n)+2*(n+1))` -/
def P16428660980189823361.Spec : Prop :=
  ∀ n, P16428660980189823361.a n = A079316 n

end A079316

/-! ## A079316.P9181433612716107105

`A002265(A079317(n)+2*(n+3))`
-/

namespace A079316.P9181433612716107105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A079317 n + (2 * (n + 3) : ℤ)).toNat

end

end A079316.P9181433612716107105

namespace A079316

/-- `A002265(A079317(n)+2*(n+3))` -/
def P9181433612716107105.Spec : Prop :=
  ∀ n, P9181433612716107105.a n = A079316 n

end A079316

/-!
# A079317: Number of ON cells after n generations of cellular automaton on square grid in which cells which share exactly one edge with an ON cell change their state.

The programs for A079317, the canonical program `A079317.P15815636919739779540` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079317 has offset 0).

The definition of A079317 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079317.P15815636919739779540

`A147582(n+1)+a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A079317

/-- `A147582(n+1)+a(n-2)` -/
def P15815636919739779540.Spec : Prop :=
  ∀ n, P15815636919739779540.a n = A079317 n

theorem P15815636919739779540.correct : P15815636919739779540.Spec := by
  intro n
  simp only [A079317]

end A079317

/-! ## A079317.P10155276206913567105

`1+A147562(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A079317.P10155276206913567105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + A147562 (n + 1) - a (n - 1)

end

end A079317.P10155276206913567105

namespace A079317

/-- `1+A147562(n+1)-a(n-1)` -/
def P10155276206913567105.Spec : Prop :=
  ∀ n, P10155276206913567105.a n = A079317 n

end A079317

/-! ## A079317.P17767725684274120851

`2*A151917(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A079317.P17767725684274120851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A151917 (n + 1) - a (n - 1)

end

end A079317.P17767725684274120851

namespace A079317

/-- `2*A151917(n+1)-a(n-1)` -/
def P17767725684274120851.Spec : Prop :=
  ∀ n, P17767725684274120851.a n = A079317 n

end A079317

/-! ## A079317.P7141268915261084616

`A273409(n)-∑[∑[A151921(n)]]`
-/

namespace A079317.P7141268915261084616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151921 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273409 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079317.P7141268915261084616

namespace A079317

/-- `A273409(n)-∑[∑[A151921(n)]]` -/
def P7141268915261084616.Spec : Prop :=
  ∀ n, P7141268915261084616.a n = A079317 n

end A079317

/-! ## A079317.P8195845183703438512

`∑[A151921(n+1)]`
-/

namespace A079317.P8195845183703438512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151921 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079317.P8195845183703438512

namespace A079317

/-- `∑[A151921(n+1)]` -/
def P8195845183703438512.Spec : Prop :=
  ∀ n, P8195845183703438512.a n = A079317 n

end A079317

/-!
# A079318: a(0) = 1; for n > 0, a(n) = (3^(A000120(n)-1) + 1)/2.

The programs for A079318, the canonical program `A079318.P1413714621886899686` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079318 has offset 0).

The definition of A079318 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079318.P15068507624560205253

`3*a(and(n, n-1))-1-char[2^n]` with `a(0)=1`
-/

namespace A079318.P15068507624560205253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat - 1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A079318.P15068507624560205253

namespace A079318

/-- `3*a(and(n, n-1))-1-char[2^n]` -/
def P15068507624560205253.Spec : Prop :=
  ∀ n, P15068507624560205253.a n = A079318 n

end A079318

/-! ## A079318.P6378156907660494795

`ceil(A079314(n)/2)`
-/

namespace A079318.P6378156907660494795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A079314 n : ℚ) / 2⌉

end

end A079318.P6378156907660494795

namespace A079318

/-- `ceil(A079314(n)/2)` -/
def P6378156907660494795.Spec : Prop :=
  ∀ n, P6378156907660494795.a n = A079318 n

end A079318

/-! ## A079318.P1413714621886899686

`ceil(A162784(n)/3)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A079318

/-- `ceil(A162784(n)/3)` -/
def P1413714621886899686.Spec : Prop :=
  ∀ n, P1413714621886899686.a n = A079318 n

theorem P1413714621886899686.correct : P1413714621886899686.Spec := by
  intro n
  simp only [A079318]

end A079318

/-! ## A079318.P12062755611069982513

`ceil(A048883(n)/6)`
-/

namespace A079318.P12062755611069982513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048883 n : ℚ) / 6⌉

end

end A079318.P12062755611069982513

namespace A079318

/-- `ceil(A048883(n)/6)` -/
def P12062755611069982513.Spec : Prop :=
  ∀ n, P12062755611069982513.a n = A079318 n

end A079318

/-! ## A079318.P14094468636855065951

`ceil(A151712(n)/6)`
-/

namespace A079318.P14094468636855065951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A151712 n : ℚ) / 6⌉

end

end A079318.P14094468636855065951

namespace A079318

/-- `ceil(A151712(n)/6)` -/
def P14094468636855065951.Spec : Prop :=
  ∀ n, P14094468636855065951.a n = A079318 n

end A079318

/-! ## A079318.P9117443430344987747

`A162784(and(n, n-1))`
-/

namespace A079318.P9117443430344987747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162784 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

end

end A079318.P9117443430344987747

namespace A079318

/-- `A162784(and(n, n-1))` -/
def P9117443430344987747.Spec : Prop :=
  ∀ n, P9117443430344987747.a n = A079318 n

end A079318

/-! ## A079318.P2737636724482182469

`ceil(Δ[A151917(n)/4])`
-/

namespace A079318.P2737636724482182469
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151917 n : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A079318.P2737636724482182469

namespace A079318

/-- `ceil(Δ[A151917(n)/4])` -/
def P2737636724482182469.Spec : Prop :=
  ∀ n, P2737636724482182469.a n = A079318 n

end A079318

/-! ## A079318.P5683597867203910569

`ceil(Δ[A147562(n)/8])`
-/

namespace A079318.P5683597867203910569
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147562 n : ℚ) / 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A079318.P5683597867203910569

namespace A079318

/-- `ceil(Δ[A147562(n)/8])` -/
def P5683597867203910569.Spec : Prop :=
  ∀ n, P5683597867203910569.a n = A079318 n

end A079318

/-! ## A079318.P4381512260163664892

`ceil(A147582(n+1)/8)`
-/

namespace A079318.P4381512260163664892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A147582 (n + 1) : ℚ) / 8⌉

end

end A079318.P4381512260163664892

namespace A079318

/-- `ceil(A147582(n+1)/8)` -/
def P4381512260163664892.Spec : Prop :=
  ∀ n, P4381512260163664892.a n = A079318 n

end A079318

/-! ## A079318.P6762623341973813134

`ceil(3^A000120(n)/6)`
-/

namespace A079318.P6762623341973813134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ (A000120 n : ℤ) / 6⌉

end

end A079318.P6762623341973813134

namespace A079318

/-- `ceil(3^A000120(n)/6)` -/
def P6762623341973813134.Spec : Prop :=
  ∀ n, P6762623341973813134.a n = A079318 n

end A079318

/-! ## A079318.P5170947214655603194

`ceil(A161411(n+1)/24)`
-/

namespace A079318.P5170947214655603194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A161411 (n + 1) : ℚ) / 24⌉

end

end A079318.P5170947214655603194

namespace A079318

/-- `ceil(A161411(n+1)/24)` -/
def P5170947214655603194.Spec : Prop :=
  ∀ n, P5170947214655603194.a n = A079318 n

end A079318

/-! ## A079318.P5497889211397391177

`A007729(A088512(n))`
-/

namespace A079318.P5497889211397391177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007729 (A088512 n).toNat

end

end A079318.P5497889211397391177

namespace A079318

/-- `A007729(A088512(n))` -/
def P5497889211397391177.Spec : Prop :=
  ∀ n, P5497889211397391177.a n = A079318 n

end A079318

/-! ## A079318.P7351003129725285311

`A079314(n)/A040000(n)`
-/

namespace A079318.P7351003129725285311
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079314 n : ℚ) / (A040000 n : ℚ)

end

end A079318.P7351003129725285311

namespace A079318

/-- `A079314(n)/A040000(n)` -/
def P7351003129725285311.Spec : Prop :=
  ∀ n, P7351003129725285311.a n = (A079318 n : ℚ)

end A079318

/-! ## A079318.P12947213451144861280

`A236313(A151787(n+1))`
-/

namespace A079318.P12947213451144861280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236313 (A151787 (n + 1)).toNat

end

end A079318.P12947213451144861280

namespace A079318

/-- `A236313(A151787(n+1))` -/
def P12947213451144861280.Spec : Prop :=
  ∀ n, P12947213451144861280.a n = A079318 n

end A079318

/-! ## A079318.P13297900678656857082

`A079314(n)/A048896(A048896(2*n))`
-/

namespace A079318.P13297900678656857082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079314 n : ℚ) / (A048896 (A048896 (2 * n)).toNat : ℚ)

end

end A079318.P13297900678656857082

namespace A079318

/-- `A079314(n)/A048896(A048896(2*n))` -/
def P13297900678656857082.Spec : Prop :=
  ∀ n, P13297900678656857082.a n = (A079318 n : ℚ)

end A079318

/-! ## A079318.P14808932000818165089

`A162784(2*n+1)-A147582(n+1)`
-/

namespace A079318.P14808932000818165089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162784 (2 * n + 1) - A147582 (n + 1)

end

end A079318.P14808932000818165089

namespace A079318

/-- `A162784(2*n+1)-A147582(n+1)` -/
def P14808932000818165089.Spec : Prop :=
  ∀ n, P14808932000818165089.a n = A079318 n

end A079318

/-! ## A079318.P15726542417186110072

`A079314(A160723(n+1))/2`
-/

namespace A079318.P15726542417186110072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079314 (A160723 (n + 1)).toNat : ℚ) / 2

end

end A079318.P15726542417186110072

namespace A079318

/-- `A079314(A160723(n+1))/2` -/
def P15726542417186110072.Spec : Prop :=
  ∀ n, P15726542417186110072.a n = (A079318 n : ℚ)

end A079318

/-! ## A079318.P12574732045792570401

`A079314(A256251(n))/2`
-/

namespace A079318.P12574732045792570401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079314 (A256251 n).toNat : ℚ) / 2

end

end A079318.P12574732045792570401

namespace A079318

/-- `A079314(A256251(n))/2` -/
def P12574732045792570401.Spec : Prop :=
  ∀ n, P12574732045792570401.a n = (A079318 n : ℚ)

end A079318

/-! ## A079318.P3249767700660806529

`A162784(2*n+1)-A079315(2*n+1)`
-/

namespace A079318.P3249767700660806529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162784 (2 * n + 1) - A079315 (2 * n + 1)

end

end A079318.P3249767700660806529

namespace A079318

/-- `A162784(2*n+1)-A079315(2*n+1)` -/
def P3249767700660806529.Spec : Prop :=
  ∀ n, P3249767700660806529.a n = A079318 n

end A079318

/-! ## A079318.P12482321611028742192

`A004525(A079314(n))`
-/

namespace A079318.P12482321611028742192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A079314 n).toNat

end

end A079318.P12482321611028742192

namespace A079318

/-- `A004525(A079314(n))` -/
def P12482321611028742192.Spec : Prop :=
  ∀ n, P12482321611028742192.a n = A079318 n

end A079318

/-!
# A079319: a(0) = 1; for n >= 1, a(n) = 4*a(n-1) - (2^n - 1).

The programs for A079319, the canonical program `A079319.P9067356068314452929` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079319 has offset 0).

The definition of A079319 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-(2^n-1)` (program `A079319.P9067356068314452929`, by `A079319.P9067356068314452929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079319.P16328379995867717818

`ogf((1-4x+2x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A079319.P16328379995867717818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 2] [1, -7, 14, -8] n

end

end A079319.P16328379995867717818

namespace A079319

/-- `ogf((1-4x+2x^2)/(1-7x+14x^2-8x^3))` -/
def P16328379995867717818.Spec : Prop :=
  ∀ n, P16328379995867717818.a n = A079319 n

/-- Found by the tactic `generating_function`. -/
theorem P16328379995867717818.correct : P16328379995867717818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079319, Nat.add_sub_cancel, A079319.P16328379995867717818.a, A079319.P9067356068314452929.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A079319

/-! ## A079319.P8855879071629460173

`2^n+(4^n-1)/3`
-/

namespace A079319.P8855879071629460173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) + ((4 ^ n : ℤ) - 1 : ℚ) / 3

end

end A079319.P8855879071629460173

namespace A079319

/-- `2^n+(4^n-1)/3` -/
def P8855879071629460173.Spec : Prop :=
  ∀ n, P8855879071629460173.a n = (A079319 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8855879071629460173.correct : P8855879071629460173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A079319, Nat.add_sub_cancel, A079319.P8855879071629460173.a, A079319.P9067356068314452929.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A079319, Nat.add_sub_cancel, A079319.P8855879071629460173.a, A079319.P9067356068314452929.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A079319

/-! ## A079319.P9067356068314452929

`4*a(n-1)-(2^n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079319

/-- `4*a(n-1)-(2^n-1)` -/
def P9067356068314452929.Spec : Prop :=
  ∀ n, P9067356068314452929.a n = A079319 n

theorem P9067356068314452929.correct : P9067356068314452929.Spec := by
  intro n
  simp only [A079319]

end A079319

/-! ## A079319.P11814550311968161891

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A079319.P11814550311968161891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A079319.P11814550311968161891

namespace A079319

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P11814550311968161891.Spec : Prop :=
  ∀ n, P11814550311968161891.a n = A079319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11814550311968161891.correct : P11814550311968161891.Spec := by
  sequence_tactic Tactics.keepers_merged [A079319] [A079319.P11814550311968161891.a, A079319.P9067356068314452929.a] []

end A079319

/-! ## A079319.P16841848767121366205

`∑{#}[2^n-1, A079314(#)]`
-/

namespace A079319.P16841848767121366205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A079314 k

end

end A079319.P16841848767121366205

namespace A079319

/-- `∑{#}[2^n-1, A079314(#)]` -/
def P16841848767121366205.Spec : Prop :=
  ∀ n, P16841848767121366205.a n = A079319 n

end A079319

/-! ## A079319.P10154748398148251684

`∑[ogf((1-4x+2x^2)/(1-6x+8x^2))]`
-/

namespace A079319.P10154748398148251684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 2] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079319.P10154748398148251684

namespace A079319

/-- `∑[ogf((1-4x+2x^2)/(1-6x+8x^2))]` -/
def P10154748398148251684.Spec : Prop :=
  ∀ n, P10154748398148251684.a n = A079319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10154748398148251684.correct : P10154748398148251684.Spec := by
  sequence_tactic Tactics.keepers_merged [A079319] [A079319.P10154748398148251684.f1, A079319.P10154748398148251684.a, A079319.P9067356068314452929.a] []

end A079319

/-! ## A079319.P11766885785775292852

`∑[ceil(sqrt(a(n-1))*2^n)]` with `a(0)=1`
-/

namespace A079319.P11766885785775292852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌈Real.sqrt (f1 (n - 1) : ℝ) * (2 ^ n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079319.P11766885785775292852

namespace A079319

/-- `∑[ceil(sqrt(a(n-1))*2^n)]` -/
def P11766885785775292852.Spec : Prop :=
  ∀ n, P11766885785775292852.a n = A079319 n

end A079319

/-! ## A079319.P16939408385998188359

`∑[round(sqrt(a(n-1))*2^n)]` with `a(0)=1`
-/

namespace A079319.P16939408385998188359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.sqrt (f1 (n - 1) : ℝ) * (2 ^ n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079319.P16939408385998188359

namespace A079319

/-- `∑[round(sqrt(a(n-1))*2^n)]` -/
def P16939408385998188359.Spec : Prop :=
  ∀ n, P16939408385998188359.a n = A079319 n

end A079319

/-! ## A079319.P12987750704954089652

`4*a(n-1)+1-2^n` with `a(0)=1`
-/

namespace A079319.P12987750704954089652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + 1 - (2 ^ n : ℤ)

end

end A079319.P12987750704954089652

namespace A079319

/-- `4*a(n-1)+1-2^n` -/
def P12987750704954089652.Spec : Prop :=
  ∀ n, P12987750704954089652.a n = A079319 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12987750704954089652.correct : P12987750704954089652.Spec := by
  intro n
  simp only [A079319, Nat.add_sub_cancel, A079319.P12987750704954089652.a, A079319.P9067356068314452929.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079319

/-! ## A079319.P10514836105936315961

`∑[2*(3*a(n-1)-4*a(n-2))]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A079319.P10514836105936315961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  2 * (3 * f1 (n - 1) - 4 * f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079319.P10514836105936315961

namespace A079319

/-- `∑[2*(3*a(n-1)-4*a(n-2))]` -/
def P10514836105936315961.Spec : Prop :=
  ∀ n, P10514836105936315961.a n = A079319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10514836105936315961.correct : P10514836105936315961.Spec := by
  sequence_tactic Tactics.keepers_merged [A079319] [A079319.P10514836105936315961.f1, A079319.P10514836105936315961.a, A079319.P9067356068314452929.a] []

end A079319

/-! ## A079319.P9965491888174136740

`∑[A113979(2*n)]`
-/

namespace A079319.P9965491888174136740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113979 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079319.P9965491888174136740

namespace A079319

/-- `∑[A113979(2*n)]` -/
def P9965491888174136740.Spec : Prop :=
  ∀ n, P9965491888174136740.a n = A079319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9965491888174136740.correct : P9965491888174136740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079319] [A079319.P9965491888174136740.f1, A079319.P9965491888174136740.a, A079319.P9067356068314452929.a] [A113979, A113979.P6023642388106884257.a]

end A079319

/-! ## A079319.P6631050993440222555

`(A239679(n)-4)/3`
-/

namespace A079319.P6631050993440222555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239679 n - 4 : ℚ) / 3

end

end A079319.P6631050993440222555

namespace A079319

/-- `(A239679(n)-4)/3` -/
def P6631050993440222555.Spec : Prop :=
  ∀ n, P6631050993440222555.a n = (A079319 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6631050993440222555.correct : P6631050993440222555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079319] [A079319.P6631050993440222555.a, A079319.P9067356068314452929.a] [A239679, A239679.P8427469795085687671.a]

end A079319

/-! ## A079319.P14733852358399659302

`(∑[A343175(n)]-n)/2`
-/

namespace A079319.P14733852358399659302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343175 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) : ℤ) : ℚ) / 2

end

end A079319.P14733852358399659302

namespace A079319

/-- `(∑[A343175(n)]-n)/2` -/
def P14733852358399659302.Spec : Prop :=
  ∀ n, P14733852358399659302.a n = (A079319 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14733852358399659302.correct : P14733852358399659302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079319] [A079319.P14733852358399659302.f1, A079319.P14733852358399659302.a, A079319.P9067356068314452929.a] [A343175, A343175.P10641088784924267401.a]

end A079319

/-! ## A079319.P7596190997313934977

`∑[floor((A000051(n)/2)²)]`
-/

namespace A079319.P7596190997313934977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A000051 n : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079319.P7596190997313934977

namespace A079319

/-- `∑[floor((A000051(n)/2)²)]` -/
def P7596190997313934977.Spec : Prop :=
  ∀ n, P7596190997313934977.a n = A079319 n

end A079319

/-! ## A079319.P18234550597734216760

`∑{#}[n, C(n, #)*A094388(#)]`
-/

namespace A079319.P18234550597734216760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A094388 k

end

end A079319.P18234550597734216760

namespace A079319

/-- `∑{#}[n, C(n, #)*A094388(#)]` -/
def P18234550597734216760.Spec : Prop :=
  ∀ n, P18234550597734216760.a n = A079319 n

end A079319

/-! ## A079319.P3850497093964937342

`A028402(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A079319.P3850497093964937342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A028402 n + a (n - 1)

end

end A079319.P3850497093964937342

namespace A079319

/-- `A028402(n)+a(n-1)` -/
def P3850497093964937342.Spec : Prop :=
  ∀ n, P3850497093964937342.a n = A079319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3850497093964937342.correct : P3850497093964937342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079319] [A079319.P3850497093964937342.a, A079319.P9067356068314452929.a] [A028402, A028402.P13914117859844792663.a]

end A079319

/-! ## A079319.P2677158013950996116

`A170938(n)%A321358(n)`
-/

namespace A079319.P2677158013950996116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A170938 n) (A321358 n)

end

end A079319.P2677158013950996116

namespace A079319

/-- `A170938(n)%A321358(n)` -/
def P2677158013950996116.Spec : Prop :=
  ∀ n, P2677158013950996116.a n = A079319 n

end A079319

/-! ## A079319.P12912748865214599882

`A330246(n)%A171499(n)`
-/

namespace A079319.P12912748865214599882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A330246 n) (A171499 n)

end

end A079319.P12912748865214599882

namespace A079319

/-- `A330246(n)%A171499(n)` -/
def P12912748865214599882.Spec : Prop :=
  ∀ n, P12912748865214599882.a n = A079319 n

end A079319

/-! ## A079319.P4642558122365145348

`A164051(n+1)%A199210(n)`
-/

namespace A079319.P4642558122365145348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A164051 (n + 1)) (A199210 n)

end

end A079319.P4642558122365145348

namespace A079319

/-- `A164051(n+1)%A199210(n)` -/
def P4642558122365145348.Spec : Prop :=
  ∀ n, P4642558122365145348.a n = A079319 n

end A079319

/-!
# A079320: CATS sequence: cube-add-then-sort variation of RATS (reverse, add then sort) sequence.

The programs for A079320, there is no canonical definition to state claims against.
-/

/-! ## A079320.P3960825413540091460

`A004185((n+2)^3+n+2)`
-/

namespace A079320.P3960825413540091460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 ((n + 2) ^ 3 + (n + 2))

end

end A079320.P3960825413540091460

/-!
# A079321: Composite numbers of the form 1^1 * 2^2 * 3^3 * 4^4 * ... * n^n + 1.

The programs for A079321, there is no canonical definition to state claims against.
-/

/-! ## A079321.P9384732651430694961

`A002109(n+4)+1`
-/

namespace A079321.P9384732651430694961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002109 (n + 4) + 1

end

end A079321.P9384732651430694961

/-!
# A079322: Composite numbers of the form 1^1 * 2^2 * 3^3 * 4^4 * ... * n^n + 11.

The programs for A079322, there is no canonical definition to state claims against.
-/

/-! ## A079322.P1488478660674614509

`∏[(n+1)^(n+1)]+11`
-/

namespace A079322.P1488478660674614509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 11

end

end A079322.P1488478660674614509

/-!
# A079324: k such that 2kp+1 is the first factor of a nonprime Mersenne number M(p) = 2^p - 1.

The programs for A079324, there is no canonical definition to state claims against.
-/

/-! ## A079324.P7387092229453497371

`A186283(A054723(n+1))/2`
-/

namespace A079324.P7387092229453497371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (A054723 (n + 1)).toNat : ℚ) / 2

end

end A079324.P7387092229453497371

/-! ## A079324.P11161619049967044414

`A186283(p?[A045762(n+1)])/2`
-/

namespace A079324.P11161619049967044414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045762 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A079324.P11161619049967044414

/-! ## A079324.P4882231841669627812

`A186283(p?[A143584(n+1)])/2`
-/

namespace A079324.P4882231841669627812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143584 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A079324.P4882231841669627812

/-! ## A079324.P9915364363466581365

`A186283(p?[n%(A127587(n)+n)])/2`
-/

namespace A079324.P9915364363466581365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A127587 n + (n : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A079324.P9915364363466581365

/-! ## A079324.P5802089157012771668

`A186283(p?[xor(n, A332219(n+1))+1])/2`
-/

namespace A079324.P5802089157012771668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A332219 (n + 1)) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A079324.P5802089157012771668

/-!
# A079325: a(n) is taken to be the smallest positive integer greater than a(n-1) which is consistent with the condition "n is a member of the sequence if and only if a(n) is a member of A079000".

The programs for A079325, there is no canonical definition to state claims against.
-/

/-! ## A079325.P11373728715404886203

`eq[A228351(n+1), A284468(A283522(n+1)+2)]+1`
-/

namespace A079325.P11373728715404886203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284468 (A283522 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A079325.P11373728715404886203

/-!
# A079326: a(n) = the largest number m such that if m monominoes are removed from an n X n square then an L-tromino must remain.

The programs for A079326, the canonical program `A079326.P789109088061318609` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079326 has offset 2).

The definition of A079326 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079326.P789109088061318609

`ogf((1+x+3x^2-x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079326

/-- `ogf((1+x+3x^2-x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P789109088061318609.Spec : Prop :=
  ∀ n, P789109088061318609.a n = A079326 (n + 2)

theorem P789109088061318609.correct : P789109088061318609.Spec := by
  intro n
  simp only [A079326, Nat.add_sub_cancel]

end A079326

/-! ## A079326.P12661646355097627820

`(n+2)*(2*(n+2)+(-1)^(n+2)-1)/4-1`
-/

namespace A079326.P12661646355097627820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * ((2 * (n + 2) : ℤ) + (-1) ^ (n + 2) - 1) : ℚ) / 4 - 1

end

end A079326.P12661646355097627820

namespace A079326

/-- `(n+2)*(2*(n+2)+(-1)^(n+2)-1)/4-1` -/
def P12661646355097627820.Spec : Prop :=
  ∀ n, P12661646355097627820.a n = (A079326 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12661646355097627820.correct : P12661646355097627820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079326, Nat.add_sub_cancel, A079326.P12661646355097627820.a, A079326.P789109088061318609.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A079326

/-! ## A079326.P9248471234129486537

`A204557(n+1)/(n+1)`
-/

namespace A079326.P9248471234129486537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204557 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A079326.P9248471234129486537

namespace A079326

/-- `A204557(n+1)/(n+1)` -/
def P9248471234129486537.Spec : Prop :=
  ∀ n, P9248471234129486537.a n = (A079326 (n + 2) : ℚ)

end A079326

/-! ## A079326.P2726538444478989784

`floor(or(1, n)*(3+n)/2)`
-/

namespace A079326.P2726538444478989784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 n * (3 + n) : ℚ) / 2⌋

end

end A079326.P2726538444478989784

namespace A079326

/-- `floor(or(1, n)*(3+n)/2)` -/
def P2726538444478989784.Spec : Prop :=
  ∀ n, P2726538444478989784.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P14929943215276103044

`record[or(2, n)]+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A079326.P14929943215276103044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + a (n - 2)

end

end A079326.P14929943215276103044

namespace A079326

/-- `record[or(2, n)]+a(n-2)` -/
def P14929943215276103044.Spec : Prop :=
  ∀ n, (P14929943215276103044.a n : ℤ) = A079326 (n + 2)

end A079326

/-! ## A079326.P11988967303330739711

`((n+2)*or(1, n)+n)/2`
-/

namespace A079326.P11988967303330739711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2) * Nat.lor 1 n + n : ℚ) / 2

end

end A079326.P11988967303330739711

namespace A079326

/-- `((n+2)*or(1, n)+n)/2` -/
def P11988967303330739711.Spec : Prop :=
  ∀ n, P11988967303330739711.a n = (A079326 (n + 2) : ℚ)

end A079326

/-! ## A079326.P13708546470592045104

`∑[n+2]-(n+2)/gcd(2, n)`
-/

namespace A079326.P13708546470592045104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (n + 2 : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A079326.P13708546470592045104

namespace A079326

/-- `∑[n+2]-(n+2)/gcd(2, n)` -/
def P13708546470592045104.Spec : Prop :=
  ∀ n, P13708546470592045104.a n = (A079326 (n + 2) : ℚ)

end A079326

/-! ## A079326.P15792566561727635329

`∑[lcm(2, (n+1)²)-1]/(n+1)`
-/

namespace A079326.P15792566561727635329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 ((n + 1) ^ 2) : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A079326.P15792566561727635329

namespace A079326

/-- `∑[lcm(2, (n+1)²)-1]/(n+1)` -/
def P15792566561727635329.Spec : Prop :=
  ∀ n, P15792566561727635329.a n = (A079326 (n + 2) : ℚ)

end A079326

/-! ## A079326.P15956600238869328246

`(n+2)*∑[1-a(n-1)]-1` with `a(0)=1`
-/

namespace A079326.P15956600238869328246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A079326.P15956600238869328246

namespace A079326

/-- `(n+2)*∑[1-a(n-1)]-1` -/
def P15956600238869328246.Spec : Prop :=
  ∀ n, P15956600238869328246.a n = A079326 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P15956600238869328246.correct : P15956600238869328246.Spec := by
  sequence_tactic Tactics.keepers_merged [A079326] [A079326.P15956600238869328246.f1, A079326.P15956600238869328246.a, A079326.P789109088061318609.a] []

end A079326

/-! ## A079326.P8755866384721476254

`(n+2)*a(n-1)%(n+2)-1` with `a(0)=1`
-/

namespace A079326.P8755866384721476254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 2 : ℤ) * Int.tmod (a (n - 1)) (n + 2 : ℤ) - 1

end

end A079326.P8755866384721476254

namespace A079326

/-- `(n+2)*a(n-1)%(n+2)-1` -/
def P8755866384721476254.Spec : Prop :=
  ∀ n, P8755866384721476254.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P6362928163063053849

`floor((n+3)*(n-a(n-1)/(n+2)))` with `a(0)=1`
-/

namespace A079326.P6362928163063053849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n + 3 : ℚ) * ((n : ℚ) - (a (n - 1) : ℚ) / (n + 2 : ℚ))⌋

end

end A079326.P6362928163063053849

namespace A079326

/-- `floor((n+3)*(n-a(n-1)/(n+2)))` -/
def P6362928163063053849.Spec : Prop :=
  ∀ n, P6362928163063053849.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P7982455850324391711

`a(n-2)+and(1, n+1)+2*n+1` with `a(0)=1, a(1)=2`
-/

namespace A079326.P7982455850324391711
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + Nat.land 1 (n + 1) + (2 * n + 1)

end

end A079326.P7982455850324391711

namespace A079326

/-- `a(n-2)+and(1, n+1)+2*n+1` -/
def P7982455850324391711.Spec : Prop :=
  ∀ n, (P7982455850324391711.a n : ℤ) = A079326 (n + 2)

end A079326

/-! ## A079326.P17382634868696887879

`n+a(n-2)+n+1+(n+1)%2` with `a(0)=1, a(1)=2`
-/

namespace A079326.P17382634868696887879
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  n + a (n - 2) + (n + 1 + (n + 1) % 2)

end

end A079326.P17382634868696887879

namespace A079326

/-- `n+a(n-2)+n+1+(n+1)%2` -/
def P17382634868696887879.Spec : Prop :=
  ∀ n, (P17382634868696887879.a n : ℤ) = A079326 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P17382634868696887879.correct : P17382634868696887879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079326, Nat.add_sub_cancel, A079326.P17382634868696887879.a, A079326.P789109088061318609.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079326

/-! ## A079326.P3949632565542333938

`floor(A093005(n+1)+n/2)`
-/

namespace A079326.P3949632565542333938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A093005 (n + 1) : ℚ) + (n : ℚ) / 2⌋

end

end A079326.P3949632565542333938

namespace A079326

/-- `floor(A093005(n+1)+n/2)` -/
def P3949632565542333938.Spec : Prop :=
  ∀ n, P3949632565542333938.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P8374322897985122086

`∑[A085046(n+1)%(2*n+1)+1]`
-/

namespace A079326.P8374322897985122086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085046 (n + 1)) (2 * n + 1 : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079326.P8374322897985122086

namespace A079326

/-- `∑[A085046(n+1)%(2*n+1)+1]` -/
def P8374322897985122086.Spec : Prop :=
  ∀ n, P8374322897985122086.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P5320572066263850208

`round(((n+1)*A109613(n)+2*n)/2)`
-/

namespace A079326.P5320572066263850208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 1 : ℤ) * A109613 n + (2 * n : ℤ) : ℚ) / 2)

end

end A079326.P5320572066263850208

namespace A079326

/-- `round(((n+1)*A109613(n)+2*n)/2)` -/
def P5320572066263850208.Spec : Prop :=
  ∀ n, P5320572066263850208.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P9849326885045367141

`∑[A280193(n)+A266286(n)]`
-/

namespace A079326.P9849326885045367141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 n + A266286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079326.P9849326885045367141

namespace A079326

/-- `∑[A280193(n)+A266286(n)]` -/
def P9849326885045367141.Spec : Prop :=
  ∀ n, P9849326885045367141.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P15370620202148279860

`abs(1-A093353(n+1))`
-/

namespace A079326.P15370620202148279860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A093353 (n + 1)|

end

end A079326.P15370620202148279860

namespace A079326

/-- `abs(1-A093353(n+1))` -/
def P15370620202148279860.Spec : Prop :=
  ∀ n, P15370620202148279860.a n = A079326 (n + 2)

end A079326

/-! ## A079326.P6563635696035901942

`(A289870(n+1)+n)/2`
-/

namespace A079326.P6563635696035901942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289870 (n + 1) + (n : ℤ) : ℚ) / 2

end

end A079326.P6563635696035901942

namespace A079326

/-- `(A289870(n+1)+n)/2` -/
def P6563635696035901942.Spec : Prop :=
  ∀ n, P6563635696035901942.a n = (A079326 (n + 2) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6563635696035901942.correct : P6563635696035901942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079326] [A079326.P6563635696035901942.a, A079326.P789109088061318609.a] [A289870, A289870.P8136116674077468676.a, A002378, A002378.P6342434596694243671.a, A193356, A193356.P18165301230396846274.a]

end A079326

/-! ## A079326.P12884180702686139227

`A069759(n+1)%A093353(n+1)`
-/

namespace A079326.P12884180702686139227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069759 (n + 1)) (A093353 (n + 1))

end

end A079326.P12884180702686139227

namespace A079326

/-- `A069759(n+1)%A093353(n+1)` -/
def P12884180702686139227.Spec : Prop :=
  ∀ n, P12884180702686139227.a n = A079326 (n + 2)

end A079326

/-!
# A079327: Smallest nonnegative integer x such that b^(n-1) == b^x (mod n) for all b that are 0 < b < n.

The programs for A079327, there is no canonical definition to state claims against.
-/

/-! ## A079327.P6306299136458562631

`A330342(A005451(n+1))`
-/

namespace A079327.P6306299136458562631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330342 (A005451 (n + 1)).toNat

end

end A079327.P6306299136458562631

/-! ## A079327.P8454886508876155981

`A330342(n+1)-A166260(n+1)`
-/

namespace A079327.P8454886508876155981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330342 (n + 1) - A166260 (n + 1)

end

end A079327.P8454886508876155981

/-! ## A079327.P1170500753896954891

`A005171(1+n)*A330342(n+1)`
-/

namespace A079327.P1170500753896954891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (1 + n) * A330342 (n + 1)

end

end A079327.P1170500753896954891

/-! ## A079327.P7230395357812183157

`A066247(n+1)*A330342(n+1)`
-/

namespace A079327.P7230395357812183157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (n + 1) * A330342 (n + 1)

end

end A079327.P7230395357812183157

/-! ## A079327.P16865305063081070970

`A330342(n+1)%A117291(n+1)`
-/

namespace A079327.P16865305063081070970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A330342 (n + 1)) (A117291 (n + 1))

end

end A079327.P16865305063081070970

/-! ## A079327.P12018956432829338100

`lcm(A055976(n+1), A330342(n+1))`
-/

namespace A079327.P12018956432829338100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A055976 (n + 1)) (A330342 (n + 1))

end

end A079327.P12018956432829338100

/-! ## A079327.P12081410836985228751

`(A014684(n+1)-n)*A330342(n+1)`
-/

namespace A079327.P12081410836985228751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014684 (n + 1) - (n : ℤ)) * A330342 (n + 1)

end

end A079327.P12081410836985228751

/-! ## A079327.P18141792648942312063

`char[A018252(n+1)-1]*A330342(n+1)`
-/

namespace A079327.P18141792648942312063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A330342 (n + 1)

end

end A079327.P18141792648942312063

/-! ## A079327.P2790355707250718677

`A330342(n+1)%A326582(n)`
-/

namespace A079327.P2790355707250718677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A330342 (n + 1)) (A326582 n)

end

end A079327.P2790355707250718677

/-!
# A079328: Let f(n)=A001359(n) be the smaller member of the n-th pair of twin primes. Then a(n) is the average of f(n) and f(n+1).

The programs for A079328, the canonical program `A079328.P8674289478261698644` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079328 has offset 1).

The definition of A079328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079328.P8674289478261698644

`A074953(1+n)-1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A079328

/-- `A074953(1+n)-1` -/
def P8674289478261698644.Spec : Prop :=
  ∀ n, P8674289478261698644.a n = A079328 (n + 1)

theorem P8674289478261698644.correct : P8674289478261698644.Spec := by
  intro n
  simp only [A079328, Nat.add_sub_cancel]

end A079328

/-! ## A079328.P16818675173151630944

`A079329(1+n)-2`
-/

namespace A079328.P16818675173151630944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079329 (1 + n) - 2

end

end A079328.P16818675173151630944

namespace A079328

/-- `A079329(1+n)-2` -/
def P16818675173151630944.Spec : Prop :=
  ∀ n, P16818675173151630944.a n = A079328 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16818675173151630944.correct : P16818675173151630944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079328] [A079328.P16818675173151630944.a, A079328.P8674289478261698644.a] [A074953, A074953.P15833101242279798323.a, A079329, A079329.P9609397490040032004.a, A001359, A001359.P8865495035699438537.a, A006512, A006512.P8157243218962949380.a, A077800, A077800.P16009445446139691322.a, A096281, A096281.P9870488552655544131.a]

end A079328

/-! ## A079328.P6363517045718254203

`row(C(A074953(n+1), 2))`
-/

namespace A079328.P6363517045718254203
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A074953 (n + 1)).toNat 2)

end

end A079328.P6363517045718254203

namespace A079328

/-- `row(C(A074953(n+1), 2))` -/
def P6363517045718254203.Spec : Prop :=
  ∀ n, (P6363517045718254203.a n : ℤ) = A079328 (n + 1)

end A079328

/-! ## A079328.P2477549313883629354

`record[A074953(A324344(n))-1]`
-/

namespace A079328.P2477549313883629354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074953 (A324344 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079328.P2477549313883629354

namespace A079328

/-- `record[A074953(A324344(n))-1]` -/
def P2477549313883629354.Spec : Prop :=
  ∀ n, P2477549313883629354.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P16913300111055969440

`A001359(n+1)+A040040(n+2)-A040040(n+1)`
-/

namespace A079328.P16913300111055969440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + (A040040 (n + 2) - A040040 (n + 1))

end

end A079328.P16913300111055969440

namespace A079328

/-- `A001359(n+1)+A040040(n+2)-A040040(n+1)` -/
def P16913300111055969440.Spec : Prop :=
  ∀ n, P16913300111055969440.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P5540806807740037708

`floor(sinh(log(A096281(2*(n+1)))))`
-/

namespace A079328.P5540806807740037708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (Real.log (A096281 (2 * (n + 1)) : ℝ))⌋

end

end A079328.P5540806807740037708

namespace A079328

/-- `floor(sinh(log(A096281(2*(n+1)))))` -/
def P5540806807740037708.Spec : Prop :=
  ∀ n, P5540806807740037708.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P16382956863557676483

`A163656(Δ[n²])-ceil(sin(n)²)`
-/

namespace A079328.P16382956863557676483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163656 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A079328.P16382956863557676483

namespace A079328

/-- `A163656(Δ[n²])-ceil(sin(n)²)` -/
def P16382956863557676483.Spec : Prop :=
  ∀ n, P16382956863557676483.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P18336155321730238701

`A096281(2*n+2)/2-1`
-/

namespace A079328.P18336155321730238701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (2 * n + 2) : ℚ) / 2 - 1

end

end A079328.P18336155321730238701

namespace A079328

/-- `A096281(2*n+2)/2-1` -/
def P18336155321730238701.Spec : Prop :=
  ∀ n, P18336155321730238701.a n = (A079328 (n + 1) : ℚ)

end A079328

/-! ## A079328.P4644257722126903301

`A258972(n+1)+A001097(2*n+1)`
-/

namespace A079328.P4644257722126903301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258972 (n + 1) + A001097 (2 * n + 1)

end

end A079328.P4644257722126903301

namespace A079328

/-- `A258972(n+1)+A001097(2*n+1)` -/
def P4644257722126903301.Spec : Prop :=
  ∀ n, P4644257722126903301.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P8702078458805465619

`A256262(2*n+1)+A001097(2*n+1)`
-/

namespace A079328.P8702078458805465619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256262 (2 * n + 1) + A001097 (2 * n + 1)

end

end A079328.P8702078458805465619

namespace A079328

/-- `A256262(2*n+1)+A001097(2*n+1)` -/
def P8702078458805465619.Spec : Prop :=
  ∀ n, P8702078458805465619.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P1927601632646229424

`A023443(A074953(n+1))`
-/

namespace A079328.P1927601632646229424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A074953 (n + 1)).toNat

end

end A079328.P1927601632646229424

namespace A079328

/-- `A023443(A074953(n+1))` -/
def P1927601632646229424.Spec : Prop :=
  ∀ n, P1927601632646229424.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P8728315330871462952

`A023444(A079329(n+1))`
-/

namespace A079328.P8728315330871462952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A079329 (n + 1)).toNat

end

end A079328.P8728315330871462952

namespace A079328

/-- `A023444(A079329(n+1))` -/
def P8728315330871462952.Spec : Prop :=
  ∀ n, P8728315330871462952.a n = A079328 (n + 1)

end A079328

/-! ## A079328.P556781033709198288

`A300293(A096281(2*(n+1))-1)`
-/

namespace A079328.P556781033709198288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300293 (A096281 (2 * (n + 1)) - 1).toNat

end

end A079328.P556781033709198288

namespace A079328

/-- `A300293(A096281(2*(n+1))-1)` -/
def P556781033709198288.Spec : Prop :=
  ∀ n, P556781033709198288.a n = A079328 (n + 1)

end A079328

/-!
# A079329: Let g(n)=A006512(n) be the larger member of the n-th pair of twin primes. Then a(n) is the average of g(n) and g(n+1).

The programs for A079329, the canonical program `A079329.P9609397490040032004` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079329 has offset 1).

The definition of A079329 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079329.P9609397490040032004

`A074953(1+n)+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A079329

/-- `A074953(1+n)+1` -/
def P9609397490040032004.Spec : Prop :=
  ∀ n, P9609397490040032004.a n = A079329 (n + 1)

theorem P9609397490040032004.correct : P9609397490040032004.Spec := by
  intro n
  simp only [A079329, Nat.add_sub_cancel]

end A079329

/-! ## A079329.P2549071009977107000

`A079328(1+n)+2`
-/

namespace A079329.P2549071009977107000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079328 (1 + n) + 2

end

end A079329.P2549071009977107000

namespace A079329

/-- `A079328(1+n)+2` -/
def P2549071009977107000.Spec : Prop :=
  ∀ n, P2549071009977107000.a n = A079329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2549071009977107000.correct : P2549071009977107000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079329] [A079329.P2549071009977107000.a, A079329.P9609397490040032004.a] [A074953, A074953.P15833101242279798323.a, A079328, A079328.P8674289478261698644.a, A001359, A001359.P8865495035699438537.a, A006512, A006512.P8157243218962949380.a, A077800, A077800.P16009445446139691322.a, A096281, A096281.P9870488552655544131.a]

end A079329

/-! ## A079329.P18145905806530085599

`A002822(n+1)+A177139(n+1)+A040040(n+1)`
-/

namespace A079329.P18145905806530085599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002822 (n + 1) + (A177139 (n + 1) + A040040 (n + 1))

end

end A079329.P18145905806530085599

namespace A079329

/-- `A002822(n+1)+A177139(n+1)+A040040(n+1)` -/
def P18145905806530085599.Spec : Prop :=
  ∀ n, P18145905806530085599.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P10563112692107259806

`A006512(n+1)+A040040(n+2)-A040040(n+1)`
-/

namespace A079329.P10563112692107259806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1) + (A040040 (n + 2) - A040040 (n + 1))

end

end A079329.P10563112692107259806

namespace A079329

/-- `A006512(n+1)+A040040(n+2)-A040040(n+1)` -/
def P10563112692107259806.Spec : Prop :=
  ∀ n, P10563112692107259806.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P1382863347425790396

`A163059(n+1)+A163059(n+2)-A016813(n)`
-/

namespace A079329.P1382863347425790396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163059 (n + 1) + (A163059 (n + 2) - A016813 n)

end

end A079329.P1382863347425790396

namespace A079329

/-- `A163059(n+1)+A163059(n+2)-A016813(n)` -/
def P1382863347425790396.Spec : Prop :=
  ∀ n, P1382863347425790396.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P5941628126565714642

`A001359(n+1)+A163059(n+2)-A163059(n+1)`
-/

namespace A079329.P5941628126565714642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + (A163059 (n + 2) - A163059 (n + 1))

end

end A079329.P5941628126565714642

namespace A079329

/-- `A001359(n+1)+A163059(n+2)-A163059(n+1)` -/
def P5941628126565714642.Spec : Prop :=
  ∀ n, P5941628126565714642.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P7903389154214477266

`ceil(A163656(Δ[n²])+acot(n))`
-/

namespace A079329.P7903389154214477266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A163656 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ) + SequenceMachineLib.acot (n : ℝ)⌉

end

end A079329.P7903389154214477266

namespace A079329

/-- `ceil(A163656(Δ[n²])+acot(n))` -/
def P7903389154214477266.Spec : Prop :=
  ∀ n, P7903389154214477266.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P3115709381879773775

`ceil(cosh(log(A096281(2*(n+1)))))`
-/

namespace A079329.P3115709381879773775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A096281 (2 * (n + 1)) : ℝ))⌉

end

end A079329.P3115709381879773775

namespace A079329

/-- `ceil(cosh(log(A096281(2*(n+1)))))` -/
def P3115709381879773775.Spec : Prop :=
  ∀ n, P3115709381879773775.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P10873877604403585686

`A096281(2*n+2)/2+1`
-/

namespace A079329.P10873877604403585686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (2 * n + 2) : ℚ) / 2 + 1

end

end A079329.P10873877604403585686

namespace A079329

/-- `A096281(2*n+2)/2+1` -/
def P10873877604403585686.Spec : Prop :=
  ∀ n, P10873877604403585686.a n = (A079329 (n + 1) : ℚ)

end A079329

/-! ## A079329.P16508910019925090656

`A009056(A079328(n+1))`
-/

namespace A079329.P16508910019925090656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A079328 (n + 1)).toNat

end

end A079329.P16508910019925090656

namespace A079329

/-- `A009056(A079328(n+1))` -/
def P16508910019925090656.Spec : Prop :=
  ∀ n, P16508910019925090656.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P1378549264625255734

`A020725(A074953(n+1))`
-/

namespace A079329.P1378549264625255734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A074953 (n + 1)).toNat

end

end A079329.P1378549264625255734

namespace A079329

/-- `A020725(A074953(n+1))` -/
def P1378549264625255734.Spec : Prop :=
  ∀ n, P1378549264625255734.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P2196001623114285521

`A052938(A096281(2*(n+1)))`
-/

namespace A079329.P2196001623114285521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (A096281 (2 * (n + 1))).toNat

end

end A079329.P2196001623114285521

namespace A079329

/-- `A052938(A096281(2*(n+1)))` -/
def P2196001623114285521.Spec : Prop :=
  ∀ n, P2196001623114285521.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P1658781535857742094

`A003602(A096281(2*(n+1))+1)`
-/

namespace A079329.P1658781535857742094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A096281 (2 * (n + 1)) + 1).toNat

end

end A079329.P1658781535857742094

namespace A079329

/-- `A003602(A096281(2*(n+1))+1)` -/
def P1658781535857742094.Spec : Prop :=
  ∀ n, P1658781535857742094.a n = A079329 (n + 1)

end A079329

/-! ## A079329.P1111642912405317748

`A300293(A096281(2*(n+1))+2)`
-/

namespace A079329.P1111642912405317748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300293 (A096281 (2 * (n + 1)) + 2).toNat

end

end A079329.P1111642912405317748

namespace A079329

/-- `A300293(A096281(2*(n+1))+2)` -/
def P1111642912405317748.Spec : Prop :=
  ∀ n, P1111642912405317748.a n = A079329 (n + 1)

end A079329

/-!
# A079330: Numerators of coefficients of odd powers of 1/q in the solution series for tan(x)/x=1.

The programs for A079330, there is no canonical definition to state claims against.
-/

/-! ## A079330.P1391446532531863895

`lcm(3, A059367(n))/3`
-/

namespace A079330.P1391446532531863895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A059367 n) : ℚ) / 3

end

end A079330.P1391446532531863895

/-! ## A079330.P8862013374574338634

`A059367(n)/∑[A292496(n)]`
-/

namespace A079330.P8862013374574338634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292496 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059367 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A079330.P8862013374574338634

/-!
# A079332: Values of n at which successive maxima of tan(n)/n occur.

The programs for A079332, there is no canonical definition to state claims against.
-/

/-! ## A079332.P18181040287284554580

`A249836(comp[or(n, a(n-1))])` with `a(0)=8, a(1)=0`
-/

namespace A079332.P18181040287284554580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 0] fun n f1 =>
  Nat.lor n (f1 (n - 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249836 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A079332.P18181040287284554580

/-!
# A079334: Numbers k such that k divides tau(k) and k+1 divides tau(k+1), where tau(k)=A000594(k) is Ramanujan's tau function; i.e., k and k+1 are in A063938.

The programs for A079334, there is no canonical definition to state claims against.
-/

/-! ## A079334.P15734350547718055985

`∩[A063938(n+1)-1, A063938(n+1)]`
-/

namespace A079334.P15734350547718055985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079334.P15734350547718055985

/-! ## A079334.P16715939453463227439

`A063938(eq[1, A063938(n+2)-A063938(n+1)]+1)`
-/

namespace A079334.P16715939453463227439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (n + 2) - A063938 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A079334.P16715939453463227439

/-! ## A079334.P864117763948932545

`∩[eq[0, A273650(n+1)], A063938(n+1)]`
-/

namespace A079334.P864117763948932545
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273650 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A079334.P864117763948932545

/-! ## A079334.P17469980047704216085

`∩[A063938(n+1), A023443(A063938(n+1))]`
-/

namespace A079334.P17469980047704216085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A063938 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079334.P17469980047704216085

/-! ## A079334.P2793334146057577625

`eq[A259823(A273650(n+2)), A273650(n+1)]+1`
-/

namespace A079334.P2793334146057577625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259823 (A273650 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273650 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A079334.P2793334146057577625

/-!
# A079335: Positions of 1 in the repetition-resistant sequence A079101.

The programs for A079335, there is no canonical definition to state claims against.
-/

/-! ## A079335.P1765063439002263906

`comp[A079136(1+n)-1]+1`
-/

namespace A079335.P1765063439002263906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079136 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079335.P1765063439002263906

/-! ## A079335.P2885489811049177192

`lt[0, A079101(1+n)]+1`
-/

namespace A079335.P2885489811049177192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079101 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079335.P2885489811049177192

/-! ## A079335.P7920322942275456870

`eq[1, A079101(n+1)]+1`
-/

namespace A079335.P7920322942275456870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079101 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079335.P7920322942275456870

/-! ## A079335.P3787820125417561777

`lt[0, A079101(A028310(n))]`
-/

namespace A079335.P3787820125417561777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079101 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079335.P3787820125417561777

/-! ## A079335.P13243488655742168589

`filter[A344180(n), A079101(#)]`
-/

namespace A079335.P13243488655742168589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P13243488655742168589

/-! ## A079335.P3591930187091448985

`A020725(lt[0, A079101(n+1)])`
-/

namespace A079335.P3591930187091448985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A079335.P3591930187091448985

/-! ## A079335.P3103463643825602961

`eq[1, A079101(A000007(n)+n)]`
-/

namespace A079335.P3103463643825602961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079101 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079335.P3103463643825602961

/-! ## A079335.P8620878590296560038

`filter[A092942(n+1), A079101(#)]`
-/

namespace A079335.P8620878590296560038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P8620878590296560038

/-! ## A079335.P14737411451326404160

`filter[A282738(n), A079101(#)]`
-/

namespace A079335.P14737411451326404160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P14737411451326404160

/-! ## A079335.P11691473369838439994

`filter[A133622(n+1), A079101(#)]`
-/

namespace A079335.P11691473369838439994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P11691473369838439994

/-! ## A079335.P1034063584536738787

`filter[A152271(n), A079101(#)]`
-/

namespace A079335.P1034063584536738787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P1034063584536738787

/-! ## A079335.P5079326559564341756

`filter[A158416(n), A079101(#)]`
-/

namespace A079335.P5079326559564341756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P5079326559564341756

/-! ## A079335.P4637403282597942223

`eq[1, A079101(A065033(2*n))]`
-/

namespace A079335.P4637403282597942223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079101 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079335.P4637403282597942223

/-! ## A079335.P6867365010462028560

`filter[A174571(n+1), A079101(#)]`
-/

namespace A079335.P6867365010462028560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P6867365010462028560

/-! ## A079335.P693465460427178099

`A058933(p?[A000040(n+1)*A079101(n+1)])`
-/

namespace A079335.P693465460427178099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A079101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A079335.P693465460427178099

/-! ## A079335.P16690969427147498652

`filter[A115510(n+1), A079101(#)]`
-/

namespace A079335.P16690969427147498652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079101 (f1 j).toNat = 1) n)

end

end A079335.P16690969427147498652

/-!
# A079336: A repetition-resistant sequence.

The programs for A079336, there is no canonical definition to state claims against.
-/

/-! ## A079336.P8299135207237731696

`Δ[fp[A079338(n+1)]]`
-/

namespace A079336.P8299135207237731696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079338 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079336.P8299135207237731696

/-! ## A079336.P11138965392954016672

`char[A079338(1+n)-1]`
-/

namespace A079336.P11138965392954016672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079338 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079336.P11138965392954016672

/-! ## A079336.P17928556466244415387

`char[comp[A079337(1+n)-1]]`
-/

namespace A079336.P17928556466244415387
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079337 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A079336.P17928556466244415387

/-! ## A079336.P6006046727671164326

`1-char[A079337(n+1)-1]`
-/

namespace A079336.P6006046727671164326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079337 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A079336.P6006046727671164326

/-! ## A079336.P2092506221841614564

`dr(char[A079337(A008619(n))-1]-1)`
-/

namespace A079336.P2092506221841614564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079337 (A008619 n).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1)

end

end A079336.P2092506221841614564

/-!
# A079337: Positions of 0 in the repetition-resistant sequence A079336.

The programs for A079337, there is no canonical definition to state claims against.
-/

/-! ## A079337.P3084540492099530416

`comp[A079338(1+n)-1]+1`
-/

namespace A079337.P3084540492099530416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079338 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079337.P3084540492099530416

/-! ## A079337.P2670303346338017728

`eq[0, A079336(1+n)]+1`
-/

namespace A079337.P2670303346338017728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079337.P2670303346338017728

/-! ## A079337.P1701319981617090711

`lt[n*A079336(A028310(n)), n]`
-/

namespace A079337.P1701319981617090711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A079336 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079337.P1701319981617090711

/-! ## A079337.P11541156833654600039

`eq[A000007(n), A079336(A028310(n))]`
-/

namespace A079337.P11541156833654600039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079337.P11541156833654600039

/-! ## A079337.P3930081733903664870

`comp[A000027(n+1)*A079336(n+1)]`
-/

namespace A079337.P3930081733903664870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A079336 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079337.P3930081733903664870

/-! ## A079337.P4413604864684764114

`lt[A079336(n+1)*A272577(n), 2]+1`
-/

namespace A079337.P4413604864684764114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (n + 1) * A272577 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A079337.P4413604864684764114

/-! ## A079337.P16002860404319163434

`record[1-A079336(n+1)*A122544(n+1)+n]`
-/

namespace A079337.P16002860404319163434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A079336 (n + 1) * A122544 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079337.P16002860404319163434

/-!
# A079338: Positions of 1 in the repetition-resistant sequence A079336.

The programs for A079338, there is no canonical definition to state claims against.
-/

/-! ## A079338.P10545436479619217173

`comp[A079337(1+n)-1]+1`
-/

namespace A079338.P10545436479619217173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079337 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079338.P10545436479619217173

/-! ## A079338.P14771113733204668858

`lt[0, A079336(1+n)]+1`
-/

namespace A079338.P14771113733204668858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079338.P14771113733204668858

/-! ## A079338.P11344615389339872833

`eq[1, A079336(n+1)]+1`
-/

namespace A079338.P11344615389339872833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079338.P11344615389339872833

/-! ## A079338.P1543430806516211538

`lt[0, A079336(A028310(n))]`
-/

namespace A079338.P1543430806516211538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079338.P1543430806516211538

/-! ## A079338.P3716074075779041182

`filter[A344180(n), A079336(#)]`
-/

namespace A079338.P3716074075779041182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079336 (f1 j).toNat = 1) n)

end

end A079338.P3716074075779041182

/-! ## A079338.P9415414179388545625

`A020725(lt[0, A079336(n+1)])`
-/

namespace A079338.P9415414179388545625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A079338.P9415414179388545625

/-! ## A079338.P6524354865255203689

`eq[1, A079336(A000007(n)+n)]`
-/

namespace A079338.P6524354865255203689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079338.P6524354865255203689

/-! ## A079338.P7264470498195106035

`filter[A092942(n+1), A079336(#)]`
-/

namespace A079338.P7264470498195106035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079336 (f1 j).toNat = 1) n)

end

end A079338.P7264470498195106035

/-! ## A079338.P9762365926873024264

`filter[A133622(n+1), A079336(#)]`
-/

namespace A079338.P9762365926873024264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079336 (f1 j).toNat = 1) n)

end

end A079338.P9762365926873024264

/-! ## A079338.P8325569679327672342

`filter[A152271(n), A079336(#)]`
-/

namespace A079338.P8325569679327672342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079336 (f1 j).toNat = 1) n)

end

end A079338.P8325569679327672342

/-! ## A079338.P7169809473407852093

`filter[A158416(n), A079336(#)]`
-/

namespace A079338.P7169809473407852093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079336 (f1 j).toNat = 1) n)

end

end A079338.P7169809473407852093

/-! ## A079338.P9423727806567160799

`eq[1, A079336(A065033(2*n))]`
-/

namespace A079338.P9423727806567160799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079336 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079338.P9423727806567160799

/-! ## A079338.P5001411788734823362

`filter[A174571(n+1), A079336(#)]`
-/

namespace A079338.P5001411788734823362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079336 (f1 j).toNat = 1) n)

end

end A079338.P5001411788734823362

/-!
# A079339: Least k such that the decimal representation of k*n contains only 1's and 0's.

The programs for A079339, there is no canonical definition to state claims against.
-/

/-! ## A079339.P17289993681269332876

`A004290(n+1)/(n+1)`
-/

namespace A079339.P17289993681269332876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004290 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A079339.P17289993681269332876

/-! ## A079339.P14314267243567737814

`A078242(n+1)/A078245(n+1)*A096681(n+1)`
-/

namespace A079339.P14314267243567737814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078242 (n + 1) : ℚ) / (A078245 (n + 1) : ℚ) * (A096681 (n + 1) : ℚ)

end

end A079339.P14314267243567737814

/-! ## A079339.P13629791167485292967

`A096681(2*(1+n))`
-/

namespace A079339.P13629791167485292967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096681 (2 * (1 + n))

end

end A079339.P13629791167485292967

/-! ## A079339.P17961044414634493646

`A078241(2*(n+1))/(2*(n+1))`
-/

namespace A079339.P17961044414634493646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078241 (2 * (n + 1)) : ℚ) / (2 * (n + 1) : ℚ)

end

end A079339.P17961044414634493646

/-! ## A079339.P3196103060900049300

`A096682(3*(n+1))`
-/

namespace A079339.P3196103060900049300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096682 (3 * (n + 1))

end

end A079339.P3196103060900049300

/-! ## A079339.P8843025530126417972

`A096683(4*(n+1))`
-/

namespace A079339.P8843025530126417972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096683 (4 * (n + 1))

end

end A079339.P8843025530126417972

/-! ## A079339.P9237952540909485293

`A096686(7*(n+1))`
-/

namespace A079339.P9237952540909485293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096686 (7 * (n + 1))

end

end A079339.P9237952540909485293

/-! ## A079339.P11232524977428054019

`A096687(8*(n+1))`
-/

namespace A079339.P11232524977428054019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096687 (8 * (n + 1))

end

end A079339.P11232524977428054019

/-! ## A079339.P9819548382392197853

`A007088(A257345(n+1))/(n+1)`
-/

namespace A079339.P9819548382392197853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007088 (A257345 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A079339.P9819548382392197853

/-!
# A079340: Absolute value of determinant of n X n matrix whose entries are the integers from 1 to n^2 spiraling outward, ending in a corner.

The programs for A079340, the canonical program `A079340.P18322504222559927170` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079340 has offset 1).

The definition of A079340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079340.P18322504222559927170

`(2*(n+1)²-3*(n+1)+3)*(2*(n+1)-2)!/(2*n!)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079340

/-- `(2*(n+1)²-3*(n+1)+3)*(2*(n+1)-2)!/(2*n!)` -/
def P18322504222559927170.Spec : Prop :=
  ∀ n, P18322504222559927170.a n = (A079340 (n + 1) : ℚ)

end A079340

/-! ## A079340.P6677448879059287395

`∑[A056107(n)]*A001761(n)`
-/

namespace A079340.P6677448879059287395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056107 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A001761 n

end

end A079340.P6677448879059287395

namespace A079340

/-- `∑[A056107(n)]*A001761(n)` -/
def P6677448879059287395.Spec : Prop :=
  ∀ n, P6677448879059287395.a n = A079340 (n + 1)

end A079340

/-! ## A079340.P3490241840407785526

`Δ[A006528(n)]*A001761(n)`
-/

namespace A079340.P3490241840407785526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001761 n

end

end A079340.P3490241840407785526

namespace A079340

/-- `Δ[A006528(n)]*A001761(n)` -/
def P3490241840407785526.Spec : Prop :=
  ∀ n, P3490241840407785526.a n = A079340 (n + 1)

end A079340

/-! ## A079340.P3620332257983341195

`n!*A000108(n)*Δ[A006528(n)]`
-/

namespace A079340.P3620332257983341195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A000108 n * (f1 (n + 1) - f1 n)

end

end A079340.P3620332257983341195

namespace A079340

/-- `n!*A000108(n)*Δ[A006528(n)]` -/
def P3620332257983341195.Spec : Prop :=
  ∀ n, P3620332257983341195.a n = A079340 (n + 1)

end A079340

/-! ## A079340.P10628841826459454728

`A001813(n)+A002691(n)-A000407(n)`
-/

namespace A079340.P10628841826459454728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001813 n + (A002691 n - A000407 n)

end

end A079340.P10628841826459454728

namespace A079340

/-- `A001813(n)+A002691(n)-A000407(n)` -/
def P10628841826459454728.Spec : Prop :=
  ∀ n, P10628841826459454728.a n = A079340 (n + 1)

end A079340

/-!
# A079342: Integers k that divide LS(k), where LS is the "Look and Say" function (A045918).

The programs for A079342, there is no canonical definition to state claims against.
-/

/-! ## A079342.P7514430896026543755

`A110744(record[A034887(A089868(n))])`
-/

namespace A079342.P7514430896026543755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 (A089868 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110744 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A079342.P7514430896026543755

/-!
# A079343: Period 6: repeat [0, 1, 1, 2, 3, 1]; also F(n) mod 4, where F(n) = A000045(n).

The programs for A079343, the canonical program `A079343.P14025759329890140269` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079343 has offset 0).

The definition of A079343 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)%4` (program `A079343.P14025759329890140269`, by `A079343.P14025759329890140269.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079343.P11839831908696545428

`ogf((x+2x^3+x^4)/(1-x+x^2-x^3+x^4-x^5))`
-/

namespace A079343.P11839831908696545428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 2, 1] [1, -1, 1, -1, 1, -1] n

end

end A079343.P11839831908696545428

namespace A079343

/-- `ogf((x+2x^3+x^4)/(1-x+x^2-x^3+x^4-x^5))` -/
def P11839831908696545428.Spec : Prop :=
  ∀ n, P11839831908696545428.a n = A079343 n

end A079343

/-! ## A079343.P14025759329890140269

`A000045(n)%4`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079343

/-- `A000045(n)%4` -/
def P14025759329890140269.Spec : Prop :=
  ∀ n, P14025759329890140269.a n = A079343 n

theorem P14025759329890140269.correct : P14025759329890140269.Spec := by
  intro n
  simp only [A079343]

end A079343

/-!
# A079344: F(n) mod 8, where F(n) = A000045(n) is the n-th Fibonacci number.

The programs for A079344, the canonical program `A079344.P16796247948029763275` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079344 has offset 0).

The definition of A079344 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)%8` (program `A079344.P16796247948029763275`, by `A079344.P16796247948029763275.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079344.P14432709217521506215

`ogf((x+x^3+x^4+3x^5-5x^6+6x^7+x^8)/(1-x+x^4-x^5+x^8-x^9))`
-/

namespace A079344.P14432709217521506215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1, 1, 3, -5, 6, 1] [1, -1, 0, 0, 1, -1, 0, 0, 1, -1] n

end

end A079344.P14432709217521506215

namespace A079344

/-- `ogf((x+x^3+x^4+3x^5-5x^6+6x^7+x^8)/(1-x+x^4-x^5+x^8-x^9))` -/
def P14432709217521506215.Spec : Prop :=
  ∀ n, P14432709217521506215.a n = A079344 n

end A079344

/-! ## A079344.P16796247948029763275

`A000045(n)%8`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079344

/-- `A000045(n)%8` -/
def P16796247948029763275.Spec : Prop :=
  ∀ n, P16796247948029763275.a n = A079344 n

theorem P16796247948029763275.correct : P16796247948029763275.Spec := by
  intro n
  simp only [A079344]

end A079344

/-!
# A079345: a(n) = Fibonacci(n) mod 16.

The programs for A079345, the canonical program `A079345.P11454247157661855882` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079345 has offset 0).

The definition of A079345 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)%16` (program `A079345.P11454247157661855882`, by `A079345.P11454247157661855882.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079345.P11454247157661855882

`A000045(n)%16`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079345

/-- `A000045(n)%16` -/
def P11454247157661855882.Spec : Prop :=
  ∀ n, P11454247157661855882.a n = A079345 n

theorem P11454247157661855882.correct : P11454247157661855882.Spec := by
  intro n
  simp only [A079345]

end A079345

/-!
# A079346: Primes p such that F(p-(p/5)) is the first Fibonacci number that p divides.

The programs for A079346, there is no canonical definition to state claims against.
-/

/-! ## A079346.P13074784028202132966

`record[A000040(n+1)/A116514(n+1)]`
-/

namespace A079346.P13074784028202132966
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℚ) / (A116514 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079346.P13074784028202132966

/-! ## A079346.P13053506843160194508

`A000040(lt[A080085(n+1), A001602(n+1)]+1)`
-/

namespace A079346.P13053506843160194508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A079346.P13053506843160194508

/-! ## A079346.P2511184966032631411

`∪[A038833(n), A214029(n+1)]`
-/

namespace A079346.P2511184966032631411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038833 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P2511184966032631411

/-! ## A079346.P17561104433735222011

`∪[A090953(n), A214029(n+1)]`
-/

namespace A079346.P17561104433735222011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090953 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P17561104433735222011

/-! ## A079346.P17732793611831673706

`∪[A004805(n+1), A214029(n+1)]`
-/

namespace A079346.P17732793611831673706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P17732793611831673706

/-! ## A079346.P3395510118447028331

`∪[A004816(n+1), A214029(n+1)]`
-/

namespace A079346.P3395510118447028331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P3395510118447028331

/-! ## A079346.P2808252139739443956

`∪[A005234(n+1), A214029(n+1)]`
-/

namespace A079346.P2808252139739443956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P2808252139739443956

/-! ## A079346.P5924443425306145725

`∪[A020468(n+1), A214029(n+1)]`
-/

namespace A079346.P5924443425306145725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P5924443425306145725

/-! ## A079346.P2347096369009874186

`∪[A035791(n+1), A214029(n+1)]`
-/

namespace A079346.P2347096369009874186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P2347096369009874186

/-! ## A079346.P16412136044971951004

`∪[A048420(n+1), A214029(n+1)]`
-/

namespace A079346.P16412136044971951004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079346.P16412136044971951004

/-!
# A079347: Fibonacci(p-(p/5)) is the first Fibonacci number that p divides and this is p-(p/5).

The programs for A079347, there is no canonical definition to state claims against.
-/

/-! ## A079347.P5857452407200027269

`record[A001602(1+n)]`
-/

namespace A079347.P5857452407200027269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P5857452407200027269

/-! ## A079347.P17712983673456052369

`record[A060305(n+1)/A116515(n+1)]`
-/

namespace A079347.P17712983673456052369
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060305 (n + 1) : ℚ) / (A116515 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P17712983673456052369

/-! ## A079347.P1167621646338370991

`record[A001177(A162753(n))]`
-/

namespace A079347.P1167621646338370991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A162753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P1167621646338370991

/-! ## A079347.P2201389959931606496

`A001177(A079346(1+n))`
-/

namespace A079347.P2201389959931606496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A079346 (1 + n)).toNat

end

end A079347.P2201389959931606496

/-! ## A079347.P13303210238004752417

`record[A001177(A000040(1+n))]`
-/

namespace A079347.P13303210238004752417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A000040 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P13303210238004752417

/-! ## A079347.P1730708793005252485

`record[A001177(A006530(n+2))]`
-/

namespace A079347.P1730708793005252485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A006530 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P1730708793005252485

/-! ## A079347.P8850553925161449224

`record[A001177(A008578(n+2))]`
-/

namespace A079347.P8850553925161449224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A008578 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P8850553925161449224

/-! ## A079347.P17181534048115003438

`record[A001177(A014963(n+2))]`
-/

namespace A079347.P17181534048115003438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A014963 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P17181534048115003438

/-! ## A079347.P8514677998611823332

`record[A001177(A020639(n+2))]`
-/

namespace A079347.P8514677998611823332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A020639 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P8514677998611823332

/-! ## A079347.P9406524059977187028

`record[A001177(A108546(n+1))]`
-/

namespace A079347.P9406524059977187028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001177 (A108546 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079347.P9406524059977187028

/-!
# A079348: Fibonacci(p-(p/5)) is the not the first Fibonacci number that p divides.

The programs for A079348, there is no canonical definition to state claims against.
-/

/-! ## A079348.P12921174612385850526

`A045344(lt[1, A116514(1+n)])`
-/

namespace A079348.P12921174612385850526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116514 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A079348.P12921174612385850526

/-! ## A079348.P2886872345088937385

`A065091(lt[1, A116514(1+n)])`
-/

namespace A079348.P2886872345088937385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116514 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A079348.P2886872345088937385

/-! ## A079348.P4173708229480754570

`A000040(lt[1, A116514(n+1)]+1)`
-/

namespace A079348.P4173708229480754570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A079348.P4173708229480754570

/-! ## A079348.P2376081812644863287

`A008578(lt[1, A116514(n+1)]+2)`
-/

namespace A079348.P2376081812644863287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2)

end

end A079348.P2376081812644863287

/-! ## A079348.P5239810943930830273

`eq[A016112(n), A174431(n)]`
-/

namespace A079348.P5239810943930830273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016112 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174431 (n + 1753)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079348.P5239810943930830273

/-!
# A079349: p-(p/5) where Fibonacci(p-(p/5)) is not the first Fibonacci number that p divides.

The programs for A079349, there is no canonical definition to state claims against.
-/

/-! ## A079349.P8937674230178479486

`A079348(1+n)-A100047(A079348(n+1))`
-/

namespace A079349.P8937674230178479486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079348 (1 + n) - A100047 (A079348 (n + 1)).toNat

end

end A079349.P8937674230178479486

/-! ## A079349.P4352617765415793331

`A055025(n+4)-A057077(A212684(3*n+2))`
-/

namespace A079349.P4352617765415793331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 4) - A057077 (A212684 (3 * n + 2)).toNat

end

end A079349.P4352617765415793331

/-!
# A079350: "Look and Say" (or LS) transform of A079342(n). These terms are such that A079342(n) divides a(n).

The programs for A079350, there is no canonical definition to state claims against.
-/

/-! ## A079350.P2820693363400363679

`A045918(A079342(n+1))`
-/

namespace A079350.P2820693363400363679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 (A079342 (n + 1)).toNat

end

end A079350.P2820693363400363679

/-!
# A079351: a(1)=3; for n > 1, a(n) is the smallest integer greater than a(n-1) consistent with the condition "n is in the sequence if and only if a(n) is congruent to 0 (mod 5)".

The programs for A079351, there is no canonical definition to state claims against.
-/

/-! ## A079351.P9205342843972295165

`lt[A004515(lcm(n, A244895(n))), n]`
-/

namespace A079351.P9205342843972295165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004515 (Int.lcm (n : ℤ) (A244895 n))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079351.P9205342843972295165

/-! ## A079351.P15429875279611469418

`lt[A309991(n), A027656(A250120(n))]`
-/

namespace A079351.P15429875279611469418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309991 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (A250120 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079351.P15429875279611469418

/-! ## A079351.P7408862788326666384

`a(n-1)+gcd(5, C(a(n-1), n))` with `a(0)=3`
-/

namespace A079351.P7408862788326666384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + Nat.gcd 5 (Nat.choose (a (n - 1)) n)

end

end A079351.P7408862788326666384

/-! ## A079351.P5403642165393762743

`∑[A070846(A151970(n+1))%6]`
-/

namespace A079351.P5403642165393762743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070846 (A151970 (n + 1)).toNat) 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079351.P5403642165393762743

/-! ## A079351.P4908777909496073141

`∑[A010875(A070846(A151970(n+1)))]`
-/

namespace A079351.P4908777909496073141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010875 (A070846 (A151970 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079351.P4908777909496073141

/-!
# A079352: a(1)=1, then a(n)=3*a(n-1) if n is already in the sequence, a(n)=2*a(n-1) otherwise.

The programs for A079352, there is no canonical definition to state claims against.
-/

/-! ## A079352.P7122891003434844656

`∏[A001227(A033948(∑{d}[n+1, #]²+1))]`
-/

namespace A079352.P7122891003434844656
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A033948 ((∑ d ∈ Nat.divisors (f2 n), d) ^ 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A079352.P7122891003434844656

/-! ## A079352.P13120562278333585490

`∏[A100549(A109802(n+1)%A143718(3*n+1))]`
-/

namespace A079352.P13120562278333585490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100549 (Int.tmod (A109802 (n + 1)) (A143718 (3 * n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A079352.P13120562278333585490

/-! ## A079352.P7355058756127527054

`∏[Δ[A359613(n+2)-n]]/2`
-/

namespace A079352.P7355058756127527054
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359613 (n + 2) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A079352.P7355058756127527054

/-! ## A079352.P6884307391736882134

`∏[A020639(record[A135589(n)])]`
-/

namespace A079352.P6884307391736882134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135589 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A079352.P6884307391736882134

/-! ## A079352.P9758000519235532378

`∏[A071187(∑[A370682(n+1)])]`
-/

namespace A079352.P9758000519235532378
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370682 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071187 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A079352.P9758000519235532378

/-!
# A079353: Numbers n such that the best rational approximation to H(n) with denominator <=n is an integer, where H(n) denotes the n-th harmonic number (A001008/A002805).

The programs for A079353, there is no canonical definition to state claims against.
-/

/-! ## A079353.P8245400760855333910

`A242654(n+1)+char[29]`
-/

namespace A079353.P8245400760855333910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  29

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242654 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A079353.P8245400760855333910

/-! ## A079353.P156135329172931763

`A242654(A348553(n))`
-/

namespace A079353.P156135329172931763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242654 (A348553 n).toNat

end

end A079353.P156135329172931763

/-!
# A079354: a(1)=1; a(n)=a(n-1)-1 if n is already in the sequence, a(n)=a(n-1)+3 otherwise.

The programs for A079354, the canonical program `A079354.P7640885535873418121` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079354 has offset 1).

The definition of A079354 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079354.P7640885535873418121

`ogf((1+3x+3x^2-x^3+3x^4-x^5-x^6-x^7-x^8+3x^9+2x^10)/(1-x-x^10+x^11))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079354

/-- `ogf((1+3x+3x^2-x^3+3x^4-x^5-x^6-x^7-x^8+3x^9+2x^10)/(1-x-x^10+x^11))` -/
def P7640885535873418121.Spec : Prop :=
  ∀ n, P7640885535873418121.a n = A079354 (n + 1)

theorem P7640885535873418121.correct : P7640885535873418121.Spec := by
  intro n
  simp only [A079354, Nat.add_sub_cancel]

end A079354

/-!
# A079356: a(1)=1; a(n) = a(n-1) - 2 if n is already in the sequence, a(n) = a(n-1) + 3 otherwise.

The programs for A079356, the canonical program `A079356.P15006975942143965434` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079356 has offset 1).

The definition of A079356 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079356.P15006975942143965434

`ogf((1+2x+x^2-3x^3+x^4+2x^5-4x^6+7x^7-4x^8+2x^9)/(1-2x+2x^2-2x^3+2x^4-2x^5+2x^6-2x^7+2x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079356

/-- `ogf((1+2x+x^2-3x^3+x^4+2x^5-4x^6+7x^7-4x^8+2x^9)/(1-2x+2x^2-2x^3+2x^4-2x^5+2x^6-2x^7+2x^8-2x^9+x^10))` -/
def P15006975942143965434.Spec : Prop :=
  ∀ n, P15006975942143965434.a n = A079356 (n + 1)

theorem P15006975942143965434.correct : P15006975942143965434.Spec := by
  intro n
  simp only [A079356, Nat.add_sub_cancel]

end A079356

/-!
# A079357: a(1)=1; a(n)=a(n-1)-1 if n is already in the sequence, a(n)=a(n-1)+4 otherwise.

The programs for A079357, there is no canonical definition to state claims against.
-/

/-! ## A079357.P10731721661605049395

`A141213(3*n+1)-A084964(A084964(n))`
-/

namespace A079357.P10731721661605049395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141213 (3 * n + 1) - A084964 (A084964 n).toNat

end

end A079357.P10731721661605049395

/-!
# A079358: a(n) is taken to be the smallest positive integer greater than a(n-1) which is consistent with the condition "n is a member of the sequence if and only if a(n) is not a multiple of either 3 or 4.".

The programs for A079358, there is no canonical definition to state claims against.
-/

/-! ## A079358.P16920395626603893781

`eq[A029440(n), A038189(n)]`
-/

namespace A079358.P16920395626603893781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029440 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079358.P16920395626603893781

/-! ## A079358.P13831836931593546828

`∑[A248218(A294884(A018094(n)))]`
-/

namespace A079358.P13831836931593546828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248218 (A294884 (A018094 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079358.P13831836931593546828

/-! ## A079358.P10500542619384829530

`lt[A027750(A258656(n)), A076654(n+1)]`
-/

namespace A079358.P10500542619384829530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (A258656 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076654 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079358.P10500542619384829530

/-! ## A079358.P16035268047098184321

`record[A267181(n)+A008284(n+1)]`
-/

namespace A079358.P16035268047098184321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267181 n + A008284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079358.P16035268047098184321

/-!
# A079360: Sequence of sums of alternating increasing powers of 2.

The programs for A079360, the canonical program `A079360.P8254351751828332288` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079360 has offset 0).

The definition of A079360 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079360.P14188424365147506142

`ogf((1+4x)/(1-x-2x^2+2x^3))`
-/

namespace A079360.P14188424365147506142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -1, -2, 2] n

end

end A079360.P14188424365147506142

namespace A079360

/-- `ogf((1+4x)/(1-x-2x^2+2x^3))` -/
def P14188424365147506142.Spec : Prop :=
  ∀ n, P14188424365147506142.a n = A079360 n

/-- Found by the tactic `generating_function`. -/
theorem P14188424365147506142.correct : P14188424365147506142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079360, Nat.add_sub_cancel, A079360.P14188424365147506142.a, A079360.P8254351751828332288.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A079360

/-! ## A079360.P739693300301211805

`(6-n%2)*2^ceil(n/2)-5`
-/

namespace A079360.P739693300301211805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 - ((n % 2 : ℕ) : ℤ) : ℚ) * (2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ) - 5

end

end A079360.P739693300301211805

namespace A079360

/-- `(6-n%2)*2^ceil(n/2)-5` -/
def P739693300301211805.Spec : Prop :=
  ∀ n, P739693300301211805.a n = (A079360 n : ℚ)

end A079360

/-! ## A079360.P8254351751828332288

`a(n-1)+2*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=7`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079360

/-- `a(n-1)+2*a(n-2)-2*a(n-3)` -/
def P8254351751828332288.Spec : Prop :=
  ∀ n, P8254351751828332288.a n = A079360 n

theorem P8254351751828332288.correct : P8254351751828332288.Spec := by
  intro n
  simp only [A079360]

end A079360

/-! ## A079360.P4153813663639728587

`record[2*T(n-1,k-1)+5]` with `a(0)=1`
-/

namespace A079360.P4153813663639728587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079360.P4153813663639728587

namespace A079360

/-- `record[2*T(n-1,k-1)+5]` -/
def P4153813663639728587.Spec : Prop :=
  ∀ n, (P4153813663639728587.a n : ℤ) = A079360 n

end A079360

/-! ## A079360.P9237711843527427496

`record[5+T(n-1,k-1)+T(n-1,k-1)]` with `a(0)=1`
-/

namespace A079360.P9237711843527427496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 + SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079360.P9237711843527427496

namespace A079360

/-- `record[5+T(n-1,k-1)+T(n-1,k-1)]` -/
def P9237711843527427496.Spec : Prop :=
  ∀ n, (P9237711843527427496.a n : ℤ) = A079360 n

end A079360

/-! ## A079360.P1039430088223857609

`record[2*T(n-1,k)+5]` with `a(0)=1, a(1)=1`
-/

namespace A079360.P1039430088223857609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079360.P1039430088223857609

namespace A079360

/-- `record[2*T(n-1,k)+5]` -/
def P1039430088223857609.Spec : Prop :=
  ∀ n, (P1039430088223857609.a n : ℤ) = A079360 n

end A079360

/-! ## A079360.P1850257287481014669

`∑[ogf((1+4x)/(1-2x^2))]`
-/

namespace A079360.P1850257287481014669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, 0, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P1850257287481014669

namespace A079360

/-- `∑[ogf((1+4x)/(1-2x^2))]` -/
def P1850257287481014669.Spec : Prop :=
  ∀ n, P1850257287481014669.a n = A079360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1850257287481014669.correct : P1850257287481014669.Spec := by
  sequence_tactic Tactics.keepers_merged [A079360] [A079360.P1850257287481014669.f1, A079360.P1850257287481014669.a, A079360.P8254351751828332288.a] []

end A079360

/-! ## A079360.P3019818973665529023

`∑[2*a(n-2)]` with `a(0)=1, a(1)=4`
-/

namespace A079360.P3019818973665529023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P3019818973665529023

namespace A079360

/-- `∑[2*a(n-2)]` -/
def P3019818973665529023.Spec : Prop :=
  ∀ n, (P3019818973665529023.a n : ℤ) = A079360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3019818973665529023.correct : P3019818973665529023.Spec := by
  sequence_tactic Tactics.keepers_merged [A079360] [A079360.P3019818973665529023.f1, A079360.P3019818973665529023.a, A079360.P8254351751828332288.a] []

end A079360

/-! ## A079360.P6690510545475962555

`2*a(n-2)+5` with `a(0)=1, a(1)=5`
-/

namespace A079360.P6690510545475962555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * a (n - 2) + 5

end

end A079360.P6690510545475962555

namespace A079360

/-- `2*a(n-2)+5` -/
def P6690510545475962555.Spec : Prop :=
  ∀ n, (P6690510545475962555.a n : ℤ) = A079360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6690510545475962555.correct : P6690510545475962555.Spec := by
  sequence_tactic Tactics.keepers_merged [A079360] [A079360.P6690510545475962555.a, A079360.P8254351751828332288.a] []

end A079360

/-! ## A079360.P13128274778035041330

`lcm(2, a(n-2))+5` with `a(0)=1, a(1)=5`
-/

namespace A079360.P13128274778035041330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  Nat.lcm 2 (a (n - 2)) + 5

end

end A079360.P13128274778035041330

namespace A079360

/-- `lcm(2, a(n-2))+5` -/
def P13128274778035041330.Spec : Prop :=
  ∀ n, (P13128274778035041330.a n : ℤ) = A079360 n

end A079360

/-! ## A079360.P15882327008352376037

`7-2*(1-a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A079360.P15882327008352376037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  7 - 2 * (1 - a (n - 2))

end

end A079360.P15882327008352376037

namespace A079360

/-- `7-2*(1-a(n-2))` -/
def P15882327008352376037.Spec : Prop :=
  ∀ n, P15882327008352376037.a n = A079360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15882327008352376037.correct : P15882327008352376037.Spec := by
  sequence_tactic Tactics.keepers_merged [A079360] [A079360.P15882327008352376037.a, A079360.P8254351751828332288.a] []

end A079360

/-! ## A079360.P1886083608241938424

`∑[2^∑[1-a(n-1)]]` with `a(0)=0, a(1)=2`
-/

namespace A079360.P1886083608241938424
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P1886083608241938424

namespace A079360

/-- `∑[2^∑[1-a(n-1)]]` -/
def P1886083608241938424.Spec : Prop :=
  ∀ n, P1886083608241938424.a n = (A079360 n : ℚ)

end A079360

/-! ## A079360.P15791414465935684537

`∑[a(n-2)/(1-1/2)]` with `a(0)=1, a(1)=4`
-/

namespace A079360.P15791414465935684537
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 2) / (1 - (1 : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P15791414465935684537

namespace A079360

/-- `∑[a(n-2)/(1-1/2)]` -/
def P15791414465935684537.Spec : Prop :=
  ∀ n, P15791414465935684537.a n = (A079360 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15791414465935684537.correct : P15791414465935684537.Spec := by
  sequence_tactic Tactics.offset_window_closers [A079360] [A079360.P15791414465935684537.f1, A079360.P15791414465935684537.a, A079360.P8254351751828332288.a] []

end A079360

/-! ## A079360.P8182105091157828881

`a(n-2)+a(n-2)+5` with `a(0)=1, a(1)=5`
-/

namespace A079360.P8182105091157828881
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 2) + (a (n - 2) + 5)

end

end A079360.P8182105091157828881

namespace A079360

/-- `a(n-2)+a(n-2)+5` -/
def P8182105091157828881.Spec : Prop :=
  ∀ n, (P8182105091157828881.a n : ℤ) = A079360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8182105091157828881.correct : P8182105091157828881.Spec := by
  sequence_tactic Tactics.keepers_merged [A079360] [A079360.P8182105091157828881.a, A079360.P8254351751828332288.a] []

end A079360

/-! ## A079360.P16714277731679232184

`∑[A143095(n)]`
-/

namespace A079360.P16714277731679232184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P16714277731679232184

namespace A079360

/-- `∑[A143095(n)]` -/
def P16714277731679232184.Spec : Prop :=
  ∀ n, P16714277731679232184.a n = A079360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16714277731679232184.correct : P16714277731679232184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079360] [A079360.P16714277731679232184.f1, A079360.P16714277731679232184.a, A079360.P8254351751828332288.a] [A143095, A143095.P12742843081317708221.a]

end A079360

/-! ## A079360.P3435371083068650878

`∑[A135530(n+1)]`
-/

namespace A079360.P3435371083068650878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P3435371083068650878

namespace A079360

/-- `∑[A135530(n+1)]` -/
def P3435371083068650878.Spec : Prop :=
  ∀ n, P3435371083068650878.a n = A079360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3435371083068650878.correct : P3435371083068650878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079360] [A079360.P3435371083068650878.f1, A079360.P3435371083068650878.a, A079360.P8254351751828332288.a] [A135530, A135530.P18265954216865428694.a]

end A079360

/-! ## A079360.P9203817639852014466

`∑[A076736(n+5)]`
-/

namespace A079360.P9203817639852014466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076736 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P9203817639852014466

namespace A079360

/-- `∑[A076736(n+5)]` -/
def P9203817639852014466.Spec : Prop :=
  ∀ n, P9203817639852014466.a n = A079360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9203817639852014466.correct : P9203817639852014466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079360] [A079360.P9203817639852014466.f1, A079360.P9203817639852014466.a, A079360.P8254351751828332288.a] [A076736, A076736.P17828977214609758998.a]

end A079360

/-! ## A079360.P9542008685772916103

`∑[2^A030451(n)]`
-/

namespace A079360.P9542008685772916103
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A030451 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079360.P9542008685772916103

namespace A079360

/-- `∑[2^A030451(n)]` -/
def P9542008685772916103.Spec : Prop :=
  ∀ n, P9542008685772916103.a n = (A079360 n : ℚ)

end A079360

/-! ## A079360.P771130779214394097

`A238549(n+2)-1`
-/

namespace A079360.P771130779214394097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238549 (n + 2) - 1

end

end A079360.P771130779214394097

namespace A079360

/-- `A238549(n+2)-1` -/
def P771130779214394097.Spec : Prop :=
  ∀ n, P771130779214394097.a n = A079360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P771130779214394097.correct : P771130779214394097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079360] [A079360.P771130779214394097.a, A079360.P8254351751828332288.a] [A238549, A238549.P4049361369938499386.a]

end A079360

/-! ## A079360.P9896500352369852020

`A164095(n+2)-5`
-/

namespace A079360.P9896500352369852020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164095 (n + 2) - 5

end

end A079360.P9896500352369852020

namespace A079360

/-- `A164095(n+2)-5` -/
def P9896500352369852020.Spec : Prop :=
  ∀ n, P9896500352369852020.a n = A079360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9896500352369852020.correct : P9896500352369852020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079360] [A079360.P9896500352369852020.a, A079360.P8254351751828332288.a] [A164095, A164095.P7744539145058880923.a]

end A079360

/-!
# A079361: Primes in the sequence of sums of alternating powers of 2.

The programs for A079361, there is no canonical definition to state claims against.
-/

/-! ## A079361.P2601647915948537412

`p?[∑[2*a(n-2)]]` with `a(0)=1, a(1)=4`
-/

namespace A079361.P2601647915948537412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  2 * f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A079361.P2601647915948537412

/-! ## A079361.P5307692303476576964

`p?[2*a(n-2)+5]` with `a(0)=0, a(1)=1`
-/

namespace A079361.P5307692303476576964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (n - 2) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A079361.P5307692303476576964

/-! ## A079361.P13849599681857699622

`p?[lcm(2, a(n-2))+5]` with `a(0)=0, a(1)=1`
-/

namespace A079361.P13849599681857699622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Nat.lcm 2 (f1 (n - 2)) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A079361.P13849599681857699622

/-! ## A079361.P8630506097394403358

`p?[abs(5-6*round(2^(n-2)))]`
-/

namespace A079361.P8630506097394403358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |5 - 6 * SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079361.P8630506097394403358

/-!
# A079362: Sequence of sums of alternating powers of 3.

The programs for A079362, the canonical program `A079362.P14841720760637881043` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079362 has offset 1).

The definition of A079362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079362.P15220315973116644601

`ogf((1+3x-2x^2)/(1-x-3x^2+3x^3))`
-/

namespace A079362.P15220315973116644601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -2] [1, -1, -3, 3] n

end

end A079362.P15220315973116644601

namespace A079362

/-- `ogf((1+3x-2x^2)/(1-x-3x^2+3x^3))` -/
def P15220315973116644601.Spec : Prop :=
  ∀ n, P15220315973116644601.a n = A079362 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15220315973116644601.correct : P15220315973116644601.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079362, Nat.add_sub_cancel, A079362.P15220315973116644601.a, A079362.P14841720760637881043.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079362

/-! ## A079362.P14841720760637881043

`3*a(n-2)+2` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079362

/-- `3*a(n-2)+2` -/
def P14841720760637881043.Spec : Prop :=
  ∀ n, (P14841720760637881043.a n : ℤ) = A079362 (n + 1)

theorem P14841720760637881043.correct : P14841720760637881043.Spec := by
  intro n
  simp only [A079362, Nat.add_sub_cancel]

end A079362

/-! ## A079362.P7365292061154964792

`record[2+3*T(n-1,k-1)]` with `a(0)=1, a(1)=4`
-/

namespace A079362.P7365292061154964792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  2 + 3 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079362.P7365292061154964792

namespace A079362

/-- `record[2+3*T(n-1,k-1)]` -/
def P7365292061154964792.Spec : Prop :=
  ∀ n, (P7365292061154964792.a n : ℤ) = A079362 (n + 1)

end A079362

/-! ## A079362.P13062825693671816411

`record[3*T(n-1,k)+2]` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A079362.P13062825693671816411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 4] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079362.P13062825693671816411

namespace A079362

/-- `record[3*T(n-1,k)+2]` -/
def P13062825693671816411.Spec : Prop :=
  ∀ n, (P13062825693671816411.a n : ℤ) = A079362 (n + 1)

end A079362

/-! ## A079362.P3662285425891310744

`∑[ogf((1+3x-2x^2)/(1-3x^2))]`
-/

namespace A079362.P3662285425891310744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -2] [1, 0, -3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079362.P3662285425891310744

namespace A079362

/-- `∑[ogf((1+3x-2x^2)/(1-3x^2))]` -/
def P3662285425891310744.Spec : Prop :=
  ∀ n, P3662285425891310744.a n = A079362 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3662285425891310744.correct : P3662285425891310744.Spec := by
  sequence_tactic Tactics.keepers_merged [A079362] [A079362.P3662285425891310744.f1, A079362.P3662285425891310744.a, A079362.P14841720760637881043.a] []

end A079362

/-! ## A079362.P7346996838703302672

`lcm(3, a(n-2))+2` with `a(0)=1, a(1)=4`
-/

namespace A079362.P7346996838703302672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  Nat.lcm 3 (a (n - 2)) + 2

end

end A079362.P7346996838703302672

namespace A079362

/-- `lcm(3, a(n-2))+2` -/
def P7346996838703302672.Spec : Prop :=
  ∀ n, (P7346996838703302672.a n : ℤ) = A079362 (n + 1)

end A079362

/-! ## A079362.P18242448762801214600

`∑[3*a(n-2)]` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A079362.P18242448762801214600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1] fun n f1 =>
  3 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079362.P18242448762801214600

namespace A079362

/-- `∑[3*a(n-2)]` -/
def P18242448762801214600.Spec : Prop :=
  ∀ n, (P18242448762801214600.a n : ℤ) = A079362 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18242448762801214600.correct : P18242448762801214600.Spec := by
  sequence_tactic Tactics.keepers_merged [A079362] [A079362.P18242448762801214600.f1, A079362.P18242448762801214600.a, A079362.P14841720760637881043.a] []

end A079362

/-! ## A079362.P14371583534738256302

`5-3*(1-a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A079362.P14371583534738256302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  5 - 3 * (1 - a (n - 2))

end

end A079362.P14371583534738256302

namespace A079362

/-- `5-3*(1-a(n-2))` -/
def P14371583534738256302.Spec : Prop :=
  ∀ n, P14371583534738256302.a n = A079362 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14371583534738256302.correct : P14371583534738256302.Spec := by
  sequence_tactic Tactics.keepers_merged [A079362] [A079362.P14371583534738256302.a, A079362.P14841720760637881043.a] []

end A079362

/-! ## A079362.P13881227568307524726

`∑[3^∑[1-a(n-1)]]` with `a(0)=0, a(1)=1, a(2)=-1`
-/

namespace A079362.P13881227568307524726
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079362.P13881227568307524726

namespace A079362

/-- `∑[3^∑[1-a(n-1)]]` -/
def P13881227568307524726.Spec : Prop :=
  ∀ n, P13881227568307524726.a n = (A079362 (n + 1) : ℚ)

end A079362

/-! ## A079362.P7003092491737393538

`a(n-2)/(1-2/3)+2` with `a(0)=1, a(1)=4`
-/

namespace A079362.P7003092491737393538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) / (1 - (2 : ℚ) / 3) + 2

end

end A079362.P7003092491737393538

namespace A079362

/-- `a(n-2)/(1-2/3)+2` -/
def P7003092491737393538.Spec : Prop :=
  ∀ n, P7003092491737393538.a n = (A079362 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7003092491737393538.correct : P7003092491737393538.Spec := by
  sequence_tactic Tactics.offset_window_closers [A079362] [A079362.P7003092491737393538.a, A079362.P14841720760637881043.a] []

end A079362

/-! ## A079362.P15164442592299606891

`2-a(n-2)/(2/3-1)` with `a(0)=1, a(1)=4`
-/

namespace A079362.P15164442592299606891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 - a (n - 2) / ((2 : ℚ) / 3 - 1)

end

end A079362.P15164442592299606891

namespace A079362

/-- `2-a(n-2)/(2/3-1)` -/
def P15164442592299606891.Spec : Prop :=
  ∀ n, P15164442592299606891.a n = (A079362 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15164442592299606891.correct : P15164442592299606891.Spec := by
  sequence_tactic Tactics.offset_window_closers [A079362] [A079362.P15164442592299606891.a, A079362.P14841720760637881043.a] []

end A079362

/-! ## A079362.P3340106945478551714

`∑[3^(∑[gcd(2, n+1)²]%(n+1))]`
-/

namespace A079362.P3340106945478551714
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ ((∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079362.P3340106945478551714

namespace A079362

/-- `∑[3^(∑[gcd(2, n+1)²]%(n+1))]` -/
def P3340106945478551714.Spec : Prop :=
  ∀ n, (P3340106945478551714.a n : ℤ) = A079362 (n + 1)

end A079362

/-! ## A079362.P14512542253624679850

`a(n-2)+a(n-2)+a(n-2)+2` with `a(0)=1, a(1)=4`
-/

namespace A079362.P14512542253624679850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + 2))

end

end A079362.P14512542253624679850

namespace A079362

/-- `a(n-2)+a(n-2)+a(n-2)+2` -/
def P14512542253624679850.Spec : Prop :=
  ∀ n, (P14512542253624679850.a n : ℤ) = A079362 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14512542253624679850.correct : P14512542253624679850.Spec := by
  intro n
  simp only [A079362, Nat.add_sub_cancel, A079362.P14512542253624679850.a, A079362.P14841720760637881043.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079362

/-! ## A079362.P13183456205344167377

`gcd(2, n)*A166465(n+1)-1`
-/

namespace A079362.P13183456205344167377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A166465 (n + 1) - 1

end

end A079362.P13183456205344167377

namespace A079362

/-- `gcd(2, n)*A166465(n+1)-1` -/
def P13183456205344167377.Spec : Prop :=
  ∀ n, P13183456205344167377.a n = A079362 (n + 1)

end A079362

/-! ## A079362.P7397694489750367251

`A062318(n+1)+A056449(n)`
-/

namespace A079362.P7397694489750367251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062318 (n + 1) + A056449 n

end

end A079362.P7397694489750367251

namespace A079362

/-- `A062318(n+1)+A056449(n)` -/
def P7397694489750367251.Spec : Prop :=
  ∀ n, P7397694489750367251.a n = A079362 (n + 1)

end A079362

/-! ## A079362.P7182099299621425117

`A038754(n)+A056449(n)-1`
-/

namespace A079362.P7182099299621425117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n + (A056449 n - 1)

end

end A079362.P7182099299621425117

namespace A079362

/-- `A038754(n)+A056449(n)-1` -/
def P7182099299621425117.Spec : Prop :=
  ∀ n, P7182099299621425117.a n = A079362 (n + 1)

end A079362

/-! ## A079362.P4890145072716352105

`Δ[A108411(n)]+∑[A108411(n)]`
-/

namespace A079362.P4890145072716352105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A079362.P4890145072716352105

namespace A079362

/-- `Δ[A108411(n)]+∑[A108411(n)]` -/
def P4890145072716352105.Spec : Prop :=
  ∀ n, P4890145072716352105.a n = A079362 (n + 1)

end A079362

/-! ## A079362.P12858112718462937542

`A108411(n+1)+A062318(n+1)`
-/

namespace A079362.P12858112718462937542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n + 1) + A062318 (n + 1)

end

end A079362.P12858112718462937542

namespace A079362

/-- `A108411(n+1)+A062318(n+1)` -/
def P12858112718462937542.Spec : Prop :=
  ∀ n, P12858112718462937542.a n = A079362 (n + 1)

end A079362

/-! ## A079362.P6213053509113418852

`A166552(n+1)+A108411(n)-1`
-/

namespace A079362.P6213053509113418852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166552 (n + 1) + (A108411 n - 1)

end

end A079362.P6213053509113418852

namespace A079362

/-- `A166552(n+1)+A108411(n)-1` -/
def P6213053509113418852.Spec : Prop :=
  ∀ n, P6213053509113418852.a n = A079362 (n + 1)

end A079362

/-! ## A079362.P14227166965561138000

`A254006(n+1)+A254006(n)+A062318(n+1)`
-/

namespace A079362.P14227166965561138000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 (n + 1) + A254006 n + A062318 (n + 1)

end

end A079362.P14227166965561138000

namespace A079362

/-- `A254006(n+1)+A254006(n)+A062318(n+1)` -/
def P14227166965561138000.Spec : Prop :=
  ∀ n, P14227166965561138000.a n = A079362 (n + 1)

end A079362

/-!
# A079363: Primes of the form 2*3^k - 1.

The programs for A079363, there is no canonical definition to state claims against.
-/

/-! ## A079363.P1880681831635224647

`A048473(A003307(n+1))`
-/

namespace A079363.P1880681831635224647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048473 (A003307 (n + 1)).toNat

end

end A079363.P1880681831635224647

/-! ## A079363.P10307304071694723351

`A154992(A003307(n+1)+2)`
-/

namespace A079363.P10307304071694723351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154992 (A003307 (n + 1) + 2).toNat

end

end A079363.P10307304071694723351

/-! ## A079363.P15255954143522580621

`A060647(2*A003307(n+1))`
-/

namespace A079363.P15255954143522580621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060647 (2 * A003307 (n + 1)).toNat

end

end A079363.P15255954143522580621

/-! ## A079363.P15666529935066397641

`A062547(2*A003307(n+1))`
-/

namespace A079363.P15666529935066397641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 (2 * A003307 (n + 1)).toNat

end

end A079363.P15666529935066397641

/-! ## A079363.P1777549586359825194

`∩[A005105(n+1), A048473(n)]`
-/

namespace A079363.P1777549586359825194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048473 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079363.P1777549586359825194

/-!
# A079364: Composite numbers having two composite neighbors.

The programs for A079364, the canonical program `A079364.P7722456850366406518` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079364 has offset 1).

The definition of A079364 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079364.P15459217528229885106

`lt[3, A175851(1+n)]`
-/

namespace A079364.P15459217528229885106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079364.P15459217528229885106

namespace A079364

/-- `lt[3, A175851(1+n)]` -/
def P15459217528229885106.Spec : Prop :=
  ∀ n, (P15459217528229885106.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P5116679325977614966

`lt[4, A103509(2+n)]`
-/

namespace A079364.P5116679325977614966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103509 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079364.P5116679325977614966

namespace A079364

/-- `lt[4, A103509(2+n)]` -/
def P5116679325977614966.Spec : Prop :=
  ∀ n, (P5116679325977614966.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P5669911130195001779

`eq[0, A168141(round(sqrt(n²+1)))]`
-/

namespace A079364.P5669911130195001779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168141 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079364.P5669911130195001779

namespace A079364

/-- `eq[0, A168141(round(sqrt(n²+1)))]` -/
def P5669911130195001779.Spec : Prop :=
  ∀ n, (P5669911130195001779.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P12630185665117270479

`eq[1, A323162(a(n-1)+n)]` with `a(0)=6`
-/

namespace A079364.P12630185665117270479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f2 =>
  A323162 (f2 (n - 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079364.P12630185665117270479

namespace A079364

/-- `eq[1, A323162(a(n-1)+n)]` -/
def P12630185665117270479.Spec : Prop :=
  ∀ n, (P12630185665117270479.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P7722456850366406518

`lt[1, n+1-A151799(n+3)]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079364

/-- `lt[1, n+1-A151799(n+3)]+1` -/
def P7722456850366406518.Spec : Prop :=
  ∀ n, (P7722456850366406518.a n : ℤ) = A079364 (n + 1)

theorem P7722456850366406518.correct : P7722456850366406518.Spec := by
  intro n
  simp only [A079364, Nat.add_sub_cancel]

end A079364

/-! ## A079364.P3245607829179897608

`∪[A061673(n+1), A071904(n+1)]`
-/

namespace A079364.P3245607829179897608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061673 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079364.P3245607829179897608

namespace A079364

/-- `∪[A061673(n+1), A071904(n+1)]` -/
def P3245607829179897608.Spec : Prop :=
  ∀ n, (P3245607829179897608.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P17726966524630732082

`∪[A167705(n+1), A071904(n+1)]`
-/

namespace A079364.P17726966524630732082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079364.P17726966524630732082

namespace A079364

/-- `∪[A167705(n+1), A071904(n+1)]` -/
def P17726966524630732082.Spec : Prop :=
  ∀ n, (P17726966524630732082.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P7929251491940831669

`eq[A000720(abs(3-n)+1), A000720(n+1)]`
-/

namespace A079364.P7929251491940831669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (|3 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079364.P7929251491940831669

namespace A079364

/-- `eq[A000720(abs(3-n)+1), A000720(n+1)]` -/
def P7929251491940831669.Spec : Prop :=
  ∀ n, (P7929251491940831669.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P12622546273690792512

`filter[A171845(n+2), A292438(#)]`
-/

namespace A079364.P12622546273690792512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171845 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A079364.P12622546273690792512

namespace A079364

/-- `filter[A171845(n+2), A292438(#)]` -/
def P12622546273690792512.Spec : Prop :=
  ∀ n, P12622546273690792512.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P12630631188768387561

`filter[A171845(n+2), A323162(#)]`
-/

namespace A079364.P12630631188768387561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171845 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A079364.P12630631188768387561

namespace A079364

/-- `filter[A171845(n+2), A323162(#)]` -/
def P12630631188768387561.Spec : Prop :=
  ∀ n, P12630631188768387561.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P6892945612219432445

`filter[A068780(n+1), A323162(#)]`
-/

namespace A079364.P6892945612219432445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A079364.P6892945612219432445

namespace A079364

/-- `filter[A068780(n+1), A323162(#)]` -/
def P6892945612219432445.Spec : Prop :=
  ∀ n, P6892945612219432445.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P9797313319552619820

`∩[A005381(n+1), A068780(n+1)]`
-/

namespace A079364.P9797313319552619820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079364.P9797313319552619820

namespace A079364

/-- `∩[A005381(n+1), A068780(n+1)]` -/
def P9797313319552619820.Spec : Prop :=
  ∀ n, (P9797313319552619820.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P12260276880904029925

`∩[A005381(n+1), A171845(n+1)]`
-/

namespace A079364.P12260276880904029925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079364.P12260276880904029925

namespace A079364

/-- `∩[A005381(n+1), A171845(n+1)]` -/
def P12260276880904029925.Spec : Prop :=
  ∀ n, (P12260276880904029925.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P6830122687239373556

`∩[A068780(n+1), A171845(n+1)]`
-/

namespace A079364.P6830122687239373556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079364.P6830122687239373556

namespace A079364

/-- `∩[A068780(n+1), A171845(n+1)]` -/
def P6830122687239373556.Spec : Prop :=
  ∀ n, (P6830122687239373556.a n : ℤ) = A079364 (n + 1)

end A079364

/-! ## A079364.P1618991790918450914

`record[A068780(n+2)*A323162(A068780(n+2))]`
-/

namespace A079364.P1618991790918450914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (n + 2) * A323162 (A068780 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079364.P1618991790918450914

namespace A079364

/-- `record[A068780(n+2)*A323162(A068780(n+2))]` -/
def P1618991790918450914.Spec : Prop :=
  ∀ n, P1618991790918450914.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P17445453985903496252

`A005381(eq[1, A005381(n+2)-A005381(n+1)]+1)`
-/

namespace A079364.P17445453985903496252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 2) - A005381 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A079364.P17445453985903496252

namespace A079364

/-- `A005381(eq[1, A005381(n+2)-A005381(n+1)]+1)` -/
def P17445453985903496252.Spec : Prop :=
  ∀ n, P17445453985903496252.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P8074509694574059036

`filter[A099047(n+1), A005171(#)]`
-/

namespace A079364.P8074509694574059036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A079364.P8074509694574059036

namespace A079364

/-- `filter[A099047(n+1), A005171(#)]` -/
def P8074509694574059036.Spec : Prop :=
  ∀ n, P8074509694574059036.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P5011472234552007689

`filter[A099047(n+1), A066247(#)]`
-/

namespace A079364.P5011472234552007689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A079364.P5011472234552007689

namespace A079364

/-- `filter[A099047(n+1), A066247(#)]` -/
def P5011472234552007689.Spec : Prop :=
  ∀ n, P5011472234552007689.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P8642314452227294346

`filter[A099047(n+1), A292438(#)]`
-/

namespace A079364.P8642314452227294346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A079364.P8642314452227294346

namespace A079364

/-- `filter[A099047(n+1), A292438(#)]` -/
def P8642314452227294346.Spec : Prop :=
  ∀ n, P8642314452227294346.a n = A079364 (n + 1)

end A079364

/-! ## A079364.P6097144976474673162

`filter[A099047(n+1), A323162(#)]`
-/

namespace A079364.P6097144976474673162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A079364.P6097144976474673162

namespace A079364

/-- `filter[A099047(n+1), A323162(#)]` -/
def P6097144976474673162.Spec : Prop :=
  ∀ n, P6097144976474673162.a n = A079364 (n + 1)

end A079364

/-!
# A079365: Binary expansion of a Chaitin Omega number Omega_U.

The programs for A079365, there is no canonical definition to state claims against.
-/

/-! ## A079365.P7598777038379146239

`char[A133249(1+n)-1]`
-/

namespace A079365.P7598777038379146239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133249 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079365.P7598777038379146239

/-! ## A079365.P3338855285068187022

`char[A023443(A133249(1+n))]`
-/

namespace A079365.P3338855285068187022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A133249 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079365.P3338855285068187022

/-! ## A079365.P4507126292826747564

`Δ[fp[A133249(n+1)]]`
-/

namespace A079365.P4507126292826747564
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133249 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079365.P4507126292826747564

/-! ## A079365.P13935851778284402772

`and(A072077(n+1), A178226(n))`
-/

namespace A079365.P13935851778284402772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A072077 (n + 1)) (A178226 n)

end

end A079365.P13935851778284402772

/-!
# A079367: Records in A079366.

The programs for A079367, there is no canonical definition to state claims against.
-/

/-! ## A079367.P15725258823005793494

`record[A079366(n)]`
-/

namespace A079367.P15725258823005793494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079366 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079367.P15725258823005793494

/-! ## A079367.P14776036852069043787

`A079366(A079368(n+1)-1)`
-/

namespace A079367.P14776036852069043787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079366 (A079368 (n + 1) - 1).toNat

end

end A079367.P14776036852069043787

/-!
# A079369: Costé prime expansion of e - 2.

The programs for A079369, there is no canonical definition to state claims against.
-/

/-! ## A079369.P16928481189230924057

`p?[A247063(n+1)-A275744(2*n+1)]`
-/

namespace A079369.P16928481189230924057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247063 (n + 1) - A275744 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079369.P16928481189230924057

/-!
# A079370: Records in A079369.

The programs for A079370, there is no canonical definition to state claims against.
-/

/-! ## A079370.P6224679328910749147

`record[A079369(n)]`
-/

namespace A079370.P6224679328910749147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079369 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079370.P6224679328910749147

/-! ## A079370.P1514804417043169989

`A079369(A079371(n+1)-1)`
-/

namespace A079370.P1514804417043169989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079369 (A079371 (n + 1) - 1).toNat

end

end A079370.P1514804417043169989

/-! ## A079370.P2672792948543797750

`record[A175264(A124944(n+1))]`
-/

namespace A079370.P2672792948543797750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175264 (A124944 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079370.P2672792948543797750

/-! ## A079370.P12135304457809288749

`p?[∑[A227568(A060438(n+1))]]`
-/

namespace A079370.P12135304457809288749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A060438 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079370.P12135304457809288749

/-! ## A079370.P5336056715016694429

`p?[record[A002264(A051776(n+1))]]`
-/

namespace A079370.P5336056715016694429
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A051776 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079370.P5336056715016694429

/-!
# A079371: Where records occur in A079369.

The programs for A079371, there is no canonical definition to state claims against.
-/

/-! ## A079371.P13033360109333902019

`lt[A360115(n+2), A360122(A360202(n+1))]`
-/

namespace A079371.P13033360109333902019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360115 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360122 (A360202 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079371.P13033360109333902019

/-!
# A079373: Records in A079372.

The programs for A079373, there is no canonical definition to state claims against.
-/

/-! ## A079373.P17611134678201555177

`record[A079372(n)]`
-/

namespace A079373.P17611134678201555177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079372 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079373.P17611134678201555177

/-! ## A079373.P5296813088280534520

`A079372(A079374(n+1)-1)`
-/

namespace A079373.P5296813088280534520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079372 (A079374 (n + 1) - 1).toNat

end

end A079373.P5296813088280534520

/-!
# A079376: Records in A079375.

The programs for A079376, there is no canonical definition to state claims against.
-/

/-! ## A079376.P906844842521718621

`record[A079375(n)]`
-/

namespace A079376.P906844842521718621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079376.P906844842521718621

/-! ## A079376.P1003524740400568014

`A079375(A079377(n+1)-1)`
-/

namespace A079376.P1003524740400568014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079375 (A079377 (n + 1) - 1).toNat

end

end A079376.P1003524740400568014

/-!
# A079379: Records in A079378.

The programs for A079379, there is no canonical definition to state claims against.
-/

/-! ## A079379.P14052544890121939577

`record[A079378(n)]`
-/

namespace A079379.P14052544890121939577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079379.P14052544890121939577

/-! ## A079379.P13107155685604098446

`A079378(A079380(n+1)-1)`
-/

namespace A079379.P13107155685604098446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079378 (A079380 (n + 1) - 1).toNat

end

end A079379.P13107155685604098446

/-!
# A079382: Records in A079381.

The programs for A079382, there is no canonical definition to state claims against.
-/

/-! ## A079382.P12354061012099937245

`record[A079381(n)]`
-/

namespace A079382.P12354061012099937245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079381 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079382.P12354061012099937245

/-! ## A079382.P18138610261862310515

`A079381(A079383(n+1)-1)`
-/

namespace A079382.P18138610261862310515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079381 (A079383 (n + 1) - 1).toNat

end

end A079382.P18138610261862310515

/-!
# A079383: Where records occur in A079381.

The programs for A079383, there is no canonical definition to state claims against.
-/

/-! ## A079383.P8042396740132333721

`∑[A090706(A003431(n))]`
-/

namespace A079383.P8042396740132333721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090706 (A003431 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079383.P8042396740132333721

/-! ## A079383.P1540209565421941038

`∑[A263110(A262132(n))]`
-/

namespace A079383.P1540209565421941038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263110 (A262132 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079383.P1540209565421941038

/-! ## A079383.P14922289591095400234

`A307824(A131023(n+1))`
-/

namespace A079383.P14922289591095400234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307824 (A131023 (n + 1)).toNat

end

end A079383.P14922289591095400234

/-! ## A079383.P6252118970789430725

`A383099(A069514(n+1))`
-/

namespace A079383.P6252118970789430725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383099 (A069514 (n + 1)).toNat

end

end A079383.P6252118970789430725

/-!
# A079385: Records in A079384.

The programs for A079385, there is no canonical definition to state claims against.
-/

/-! ## A079385.P305581036197538894

`record[A079384(n)]`
-/

namespace A079385.P305581036197538894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079385.P305581036197538894

/-! ## A079385.P16511786895057375420

`A079384(A079386(n+1)-1)`
-/

namespace A079385.P16511786895057375420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079384 (A079386 (n + 1) - 1).toNat

end

end A079385.P16511786895057375420

/-!
# A079386: Where records occur in A079384.

The programs for A079386, there is no canonical definition to state claims against.
-/

/-! ## A079386.P2303051342209585618

`A401408(A341390(n+7))`
-/

namespace A079386.P2303051342209585618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401408 (A341390 (n + 7)).toNat

end

end A079386.P2303051342209585618

/-!
# A079388: Records in A079387.

The programs for A079388, there is no canonical definition to state claims against.
-/

/-! ## A079388.P8163925230472184595

`record[A079387(n)]`
-/

namespace A079388.P8163925230472184595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079387 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079388.P8163925230472184595

/-! ## A079388.P15015157360240378365

`A079387(A079389(n+1)-1)`
-/

namespace A079388.P15015157360240378365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079387 (A079389 (n + 1) - 1).toNat

end

end A079388.P15015157360240378365

/-!
# A079390: a(n) = lpf(n) * lpf(n+1) * lpf(n+2), where lpf(n) = A020639(n) is the least prime factor of n.

The programs for A079390, the canonical program `A079390.P11351571199947754271` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079390 has offset 1).

The definition of A079390 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A020639(n+1)*A020639(n+2)*A020639(n+3)` (program `A079390.P11351571199947754271`, by `A079390.P11351571199947754271.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079390.P11351571199947754271

`A020639(n+1)*A020639(n+2)*A020639(n+3)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079390

/-- `A020639(n+1)*A020639(n+2)*A020639(n+3)` -/
def P11351571199947754271.Spec : Prop :=
  ∀ n, P11351571199947754271.a n = A079390 (n + 1)

theorem P11351571199947754271.correct : P11351571199947754271.Spec := by
  intro n
  simp only [A079390, Nat.add_sub_cancel]

end A079390

/-! ## A079390.P3102702133154097387

`2*A020639(n+1)*A020639(or(1, n+2))`
-/

namespace A079390.P3102702133154097387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020639 (n + 1) * A020639 (Nat.lor 1 (n + 2))

end

end A079390.P3102702133154097387

namespace A079390

/-- `2*A020639(n+1)*A020639(or(1, n+2))` -/
def P3102702133154097387.Spec : Prop :=
  ∀ n, P3102702133154097387.a n = A079390 (n + 1)

end A079390

/-! ## A079390.P11351843887804821671

`A020639(n+1)*A092067(n+1)*A092067(n+2)`
-/

namespace A079390.P11351843887804821671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A092067 (n + 1) * A092067 (n + 2)

end

end A079390.P11351843887804821671

namespace A079390

/-- `A020639(n+1)*A092067(n+1)*A092067(n+2)` -/
def P11351843887804821671.Spec : Prop :=
  ∀ n, P11351843887804821671.a n = A079390 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11351843887804821671.correct : P11351843887804821671.Spec := by
  intro n
  simp only [A079390, Nat.add_sub_cancel, A079390.P11351843887804821671.a, A079390.P11351571199947754271.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A092067, A092067.P15301257153028573810.a, A087349, A087349.P15107742474444681163.a, A061228, A061228.P15642375842617063633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079390

/-! ## A079390.P15814761189980408256

`2*A020639(n+1)*p?[A172170(n)]`
-/

namespace A079390.P15814761189980408256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A020639 (n + 1) * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A079390.P15814761189980408256

namespace A079390

/-- `2*A020639(n+1)*p?[A172170(n)]` -/
def P15814761189980408256.Spec : Prop :=
  ∀ n, P15814761189980408256.a n = A079390 (n + 1)

end A079390

/-! ## A079390.P1517253132733088341

`A020639(n+1)*A061228(p?[A172170(n)])`
-/

namespace A079390.P1517253132733088341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A061228 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A079390.P1517253132733088341

namespace A079390

/-- `A020639(n+1)*A061228(p?[A172170(n)])` -/
def P1517253132733088341.Spec : Prop :=
  ∀ n, P1517253132733088341.a n = A079390 (n + 1)

end A079390

/-! ## A079390.P9039921765249514014

`A020639(n+1)*A070229(p?[A172170(n)])`
-/

namespace A079390.P9039921765249514014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A070229 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A079390.P9039921765249514014

namespace A079390

/-- `A020639(n+1)*A070229(p?[A172170(n)])` -/
def P9039921765249514014.Spec : Prop :=
  ∀ n, P9039921765249514014.a n = A079390 (n + 1)

end A079390

/-! ## A079390.P9819390696347820324

`A020639(n+1)*A159475(p?[A172170(n)])`
-/

namespace A079390.P9819390696347820324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A159475 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A079390.P9819390696347820324

namespace A079390

/-- `A020639(n+1)*A159475(p?[A172170(n)])` -/
def P9819390696347820324.Spec : Prop :=
  ∀ n, P9819390696347820324.a n = A079390 (n + 1)

end A079390

/-! ## A079390.P687370456561324876

`A020639(n+1)*A046666(A299143(n+2)-n)`
-/

namespace A079390.P687370456561324876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A046666 (A299143 (n + 2) - (n : ℤ)).toNat

end

end A079390.P687370456561324876

namespace A079390

/-- `A020639(n+1)*A046666(A299143(n+2)-n)` -/
def P687370456561324876.Spec : Prop :=
  ∀ n, P687370456561324876.a n = A079390 (n + 1)

end A079390

/-! ## A079390.P17984462512240602721

`A014673(2*(n+1))*A014673(2*(n+2))*A014673(2*(n+3))`
-/

namespace A079390.P17984462512240602721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (2 * (n + 1)) * A014673 (2 * (n + 2)) * A014673 (2 * (n + 3))

end

end A079390.P17984462512240602721

namespace A079390

/-- `A014673(2*(n+1))*A014673(2*(n+2))*A014673(2*(n+3))` -/
def P17984462512240602721.Spec : Prop :=
  ∀ n, P17984462512240602721.a n = A079390 (n + 1)

end A079390

/-!
# A079391: Number of (simple, undirected, unlabeled, connected) graphs with n vertices which contain no induced subgraph isomorphic to C5 (cycle on 5 vertices), P5 (path on 5 vertices) or complement of P5.

The programs for A079391, there is no canonical definition to state claims against.
-/

/-! ## A079391.P1799081500634075804

`A110656(A010133(n)+A006139(n))`
-/

namespace A079391.P1799081500634075804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A010133 n + A006139 n).toNat

end

end A079391.P1799081500634075804

/-! ## A079391.P9940964129194534690

`A067760(n)+A067721(A006139(n))`
-/

namespace A079391.P9940964129194534690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 n + A067721 (A006139 n).toNat

end

end A079391.P9940964129194534690

/-! ## A079391.P1066040066592164649

`A278950(A150551(n)+A001930(n))`
-/

namespace A079391.P1066040066592164649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278950 (A150551 n + A001930 n).toNat

end

end A079391.P1066040066592164649

/-!
# A079392: Numbers k such that A000594(k) > 0 (Ramanujan's tau function is positive).

The programs for A079392, there is no canonical definition to state claims against.
-/

/-! ## A079392.P4410461618405504333

`lt[0, A000594(1+n)]+1`
-/

namespace A079392.P4410461618405504333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079392.P4410461618405504333

/-! ## A079392.P10598378443558151459

`eq[1, A040053(1+n)]+1`
-/

namespace A079392.P10598378443558151459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040053 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079392.P10598378443558151459

/-! ## A079392.P13791768608256498300

`lt[0, A308492(1+n)]+1`
-/

namespace A079392.P13791768608256498300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308492 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079392.P13791768608256498300

/-! ## A079392.P7666213021761023296

`lt[1, 1+A034777(n+1)]+1`
-/

namespace A079392.P7666213021761023296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A034777 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079392.P7666213021761023296

/-! ## A079392.P459502754726694090

`record[(n+1)*A040053(n+2)+1]`
-/

namespace A079392.P459502754726694090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A040053 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079392.P459502754726694090

/-! ## A079392.P6360402752905156359

`record[A008619(n)*A040053(A008619(n))]`
-/

namespace A079392.P6360402752905156359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n * A040053 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079392.P6360402752905156359

/-! ## A079392.P9478131339529784330

`filter[A038459(n+1), A040053(#)]`
-/

namespace A079392.P9478131339529784330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A040053 (f1 j).toNat = 1) n)

end

end A079392.P9478131339529784330

/-! ## A079392.P6758519330316007627

`filter[A115510(n+1), A040053(#)]`
-/

namespace A079392.P6758519330316007627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A040053 (f1 j).toNat = 1) n)

end

end A079392.P6758519330316007627

/-!
# A079393: Numbers for which Ramanujan's tau function is negative.

The programs for A079393, there is no canonical definition to state claims against.
-/

/-! ## A079393.P9114825721649225910

`comp[A079392(1+n)-1]+1`
-/

namespace A079393.P9114825721649225910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079392 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079393.P9114825721649225910

/-! ## A079393.P11843488096607919956

`lt[A000594(1+n), 0]+1`
-/

namespace A079393.P11843488096607919956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A079393.P11843488096607919956

/-! ## A079393.P5954795108135227884

`eq[abs(A289833(n+1)), A289833(n+1)]+2`
-/

namespace A079393.P5954795108135227884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A289833 (n + 1)|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289833 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A079393.P5954795108135227884

/-! ## A079393.P8758862877387246433

`eq[0, A040053(n+1)]+1`
-/

namespace A079393.P8758862877387246433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040053 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A079393.P8758862877387246433

/-! ## A079393.P16957183740806523859

`lt[A308492(n+1), 0]+1`
-/

namespace A079393.P16957183740806523859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308492 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A079393.P16957183740806523859

/-! ## A079393.P13667085399090801025

`lt[A034777(n+1), 1]+1`
-/

namespace A079393.P13667085399090801025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034777 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A079393.P13667085399090801025

/-! ## A079393.P10193577986343249499

`lt[A000594(A028310(n)), 0]`
-/

namespace A079393.P10193577986343249499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079393.P10193577986343249499

/-! ## A079393.P3034235326712190218

`eq[A008691(n)%A008692(n), A008691(n)]`
-/

namespace A079393.P3034235326712190218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008691 n) (A008692 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008691 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P3034235326712190218

/-! ## A079393.P3682364269082201046

`eq[A008692(n)%A008693(n), A008692(n)]`
-/

namespace A079393.P3682364269082201046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008692 n) (A008693 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008692 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P3682364269082201046

/-! ## A079393.P6830509587962341070

`eq[A008700(n)%A008702(n), A008700(n)]`
-/

namespace A079393.P6830509587962341070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008700 n) (A008702 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P6830509587962341070

/-! ## A079393.P5653141621496332911

`eq[A008688(n)%A008689(n), A008688(n)]`
-/

namespace A079393.P5653141621496332911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008688 n) (A008689 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008688 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P5653141621496332911

/-! ## A079393.P9556119335034208427

`eq[A008693(n)%A008694(n), A008693(n)]`
-/

namespace A079393.P9556119335034208427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008693 n) (A008694 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P9556119335034208427

/-! ## A079393.P13168388628408940960

`eq[A008697(n)%A008698(n), A008697(n)]`
-/

namespace A079393.P13168388628408940960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008697 n) (A008698 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008697 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P13168388628408940960

/-! ## A079393.P7511857251043312686

`eq[A008689(n)%A008690(n), A008689(n)]`
-/

namespace A079393.P7511857251043312686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008689 n) (A008690 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008689 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P7511857251043312686

/-! ## A079393.P1223535529169131524

`eq[A008690(n)%A008691(n), A008690(n)]`
-/

namespace A079393.P1223535529169131524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008690 n) (A008691 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008690 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079393.P1223535529169131524

/-!
# A079395: a(n) = prime(n)^11.

The programs for A079395, the canonical program `A079395.P17956439094879696764` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079395 has offset 1).

The definition of A079395 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^11` (program `A079395.P17956439094879696764`, by `A079395.P17956439094879696764.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079395.P17956439094879696764

`A000040(n+1)^11`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079395

/-- `A000040(n+1)^11` -/
def P17956439094879696764.Spec : Prop :=
  ∀ n, P17956439094879696764.a n = A079395 (n + 1)

theorem P17956439094879696764.correct : P17956439094879696764.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel]

end A079395

/-! ## A079395.P13363008022572926759

`Δ[A007504(n)]^11`
-/

namespace A079395.P13363008022572926759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 11

end

end A079395.P13363008022572926759

namespace A079395

/-- `Δ[A007504(n)]^11` -/
def P13363008022572926759.Spec : Prop :=
  ∀ n, P13363008022572926759.a n = A079395 (n + 1)

end A079395

/-! ## A079395.P1148347654533626254

`abs(Δ[A008348(n)])^11`
-/

namespace A079395.P1148347654533626254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| ^ 11

end

end A079395.P1148347654533626254

namespace A079395

/-- `abs(Δ[A008348(n)])^11` -/
def P1148347654533626254.Spec : Prop :=
  ∀ n, P1148347654533626254.a n = A079395 (n + 1)

end A079395

/-! ## A079395.P3290099075971730770

`abs(Δ[A117128(n)])^11`
-/

namespace A079395.P3290099075971730770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| ^ 11

end

end A079395.P3290099075971730770

namespace A079395

/-- `abs(Δ[A117128(n)])^11` -/
def P3290099075971730770.Spec : Prop :=
  ∀ n, P3290099075971730770.a n = A079395 (n + 1)

end A079395

/-! ## A079395.P17816019812101689942

`sqrt(A001248(n+1))^11`
-/

namespace A079395.P17816019812101689942
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (n + 1) : ℝ) ^ 11

end

end A079395.P17816019812101689942

namespace A079395

/-- `sqrt(A001248(n+1))^11` -/
def P17816019812101689942.Spec : Prop :=
  ∀ n, P17816019812101689942.a n = (A079395 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17816019812101689942.correct : P17816019812101689942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079395] [A079395.P17816019812101689942.a, A079395.P17956439094879696764.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A079395

/-! ## A079395.P3894744602536553825

`(A006093(n+1)+1)^11`
-/

namespace A079395.P3894744602536553825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) ^ 11

end

end A079395.P3894744602536553825

namespace A079395

/-- `(A006093(n+1)+1)^11` -/
def P3894744602536553825.Spec : Prop :=
  ∀ n, P3894744602536553825.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3894744602536553825.correct : P3894744602536553825.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P3894744602536553825.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P17660804722131896258

`(A008864(n+1)-1)^11`
-/

namespace A079395.P17660804722131896258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) - 1) ^ 11

end

end A079395.P17660804722131896258

namespace A079395

/-- `(A008864(n+1)-1)^11` -/
def P17660804722131896258.Spec : Prop :=
  ∀ n, P17660804722131896258.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17660804722131896258.correct : P17660804722131896258.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P17660804722131896258.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P16709620029683288895

`(n+1+A014689(n+1))^11`
-/

namespace A079395.P16709620029683288895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) + A014689 (n + 1)) ^ 11

end

end A079395.P16709620029683288895

namespace A079395

/-- `(n+1+A014689(n+1))^11` -/
def P16709620029683288895.Spec : Prop :=
  ∀ n, P16709620029683288895.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16709620029683288895.correct : P16709620029683288895.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P16709620029683288895.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P11468390026962986937

`A000040(n+1)*A030629(n+1)`
-/

namespace A079395.P11468390026962986937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A030629 (n + 1)

end

end A079395.P11468390026962986937

namespace A079395

/-- `A000040(n+1)*A030629(n+1)` -/
def P11468390026962986937.Spec : Prop :=
  ∀ n, P11468390026962986937.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11468390026962986937.correct : P11468390026962986937.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P11468390026962986937.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030629, A030629.P13094375079477453645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P994987050177294104

`A030516(n+1)*A050997(n+1)`
-/

namespace A079395.P994987050177294104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030516 (n + 1) * A050997 (n + 1)

end

end A079395.P994987050177294104

namespace A079395

/-- `A030516(n+1)*A050997(n+1)` -/
def P994987050177294104.Spec : Prop :=
  ∀ n, P994987050177294104.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P994987050177294104.correct : P994987050177294104.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P994987050177294104.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030516, A030516.P1711246340231228216.a, A050997, A050997.P5231147570234137425.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P1147673091924416889

`A030514(n+1)*A092759(n+1)`
-/

namespace A079395.P1147673091924416889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030514 (n + 1) * A092759 (n + 1)

end

end A079395.P1147673091924416889

namespace A079395

/-- `A030514(n+1)*A092759(n+1)` -/
def P1147673091924416889.Spec : Prop :=
  ∀ n, P1147673091924416889.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1147673091924416889.correct : P1147673091924416889.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P1147673091924416889.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030514, A030514.P11974636125371552077.a, A092759, A092759.P10365930146465751826.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P15501810810740986540

`A001248(n+1)*A179665(n+1)`
-/

namespace A079395.P15501810810740986540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) * A179665 (n + 1)

end

end A079395.P15501810810740986540

namespace A079395

/-- `A001248(n+1)*A179665(n+1)` -/
def P15501810810740986540.Spec : Prop :=
  ∀ n, P15501810810740986540.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15501810810740986540.correct : P15501810810740986540.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P15501810810740986540.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A179665, A179665.P967492933399289079.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P14261001242616445006

`A030078(n+1)*A179645(n+1)`
-/

namespace A079395.P14261001242616445006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030078 (n + 1) * A179645 (n + 1)

end

end A079395.P14261001242616445006

namespace A079395

/-- `A030078(n+1)*A179645(n+1)` -/
def P14261001242616445006.Spec : Prop :=
  ∀ n, P14261001242616445006.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14261001242616445006.correct : P14261001242616445006.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P14261001242616445006.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A179645, A179645.P9823570256898303870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P7903312079070264108

`A030631(n+1)/A000040(n+1)`
-/

namespace A079395.P7903312079070264108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030631 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A079395.P7903312079070264108

namespace A079395

/-- `A030631(n+1)/A000040(n+1)` -/
def P7903312079070264108.Spec : Prop :=
  ∀ n, P7903312079070264108.a n = (A079395 (n + 1) : ℚ)

end A079395

/-! ## A079395.P18217989126425121563

`A030637(n+1)/A092759(n+1)`
-/

namespace A079395.P18217989126425121563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030637 (n + 1) : ℚ) / (A092759 (n + 1) : ℚ)

end

end A079395.P18217989126425121563

namespace A079395

/-- `A030637(n+1)/A092759(n+1)` -/
def P18217989126425121563.Spec : Prop :=
  ∀ n, P18217989126425121563.a n = (A079395 (n + 1) : ℚ)

end A079395

/-! ## A079395.P1184168522726922776

`A138031(n+1)/A001248(n+1)`
-/

namespace A079395.P1184168522726922776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138031 (n + 1) : ℚ) / (A001248 (n + 1) : ℚ)

end

end A079395.P1184168522726922776

namespace A079395

/-- `A138031(n+1)/A001248(n+1)` -/
def P1184168522726922776.Spec : Prop :=
  ∀ n, P1184168522726922776.a n = (A079395 (n + 1) : ℚ)

end A079395

/-! ## A079395.P2585763385110950147

`A050997(n+1)²*A000040(n+1)`
-/

namespace A079395.P2585763385110950147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050997 (n + 1) ^ 2 * A000040 (n + 1)

end

end A079395.P2585763385110950147

namespace A079395

/-- `A050997(n+1)²*A000040(n+1)` -/
def P2585763385110950147.Spec : Prop :=
  ∀ n, P2585763385110950147.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2585763385110950147.correct : P2585763385110950147.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P2585763385110950147.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A050997, A050997.P5231147570234137425.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P5183585768450300156

`A030514(n+1)²*A030078(n+1)`
-/

namespace A079395.P5183585768450300156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030514 (n + 1) ^ 2 * A030078 (n + 1)

end

end A079395.P5183585768450300156

namespace A079395

/-- `A030514(n+1)²*A030078(n+1)` -/
def P5183585768450300156.Spec : Prop :=
  ∀ n, P5183585768450300156.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5183585768450300156.correct : P5183585768450300156.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P5183585768450300156.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A030514, A030514.P11974636125371552077.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P13624327149680474824

`A030078(n+1)²*A050997(n+1)`
-/

namespace A079395.P13624327149680474824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030078 (n + 1) ^ 2 * A050997 (n + 1)

end

end A079395.P13624327149680474824

namespace A079395

/-- `A030078(n+1)²*A050997(n+1)` -/
def P13624327149680474824.Spec : Prop :=
  ∀ n, P13624327149680474824.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13624327149680474824.correct : P13624327149680474824.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P13624327149680474824.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A050997, A050997.P5231147570234137425.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P8395271596215515281

`A001248(n+1)²*A092759(n+1)`
-/

namespace A079395.P8395271596215515281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) ^ 2 * A092759 (n + 1)

end

end A079395.P8395271596215515281

namespace A079395

/-- `A001248(n+1)²*A092759(n+1)` -/
def P8395271596215515281.Spec : Prop :=
  ∀ n, P8395271596215515281.a n = A079395 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8395271596215515281.correct : P8395271596215515281.Spec := by
  intro n
  simp only [A079395, Nat.add_sub_cancel, A079395.P8395271596215515281.a, A079395.P17956439094879696764.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A092759, A092759.P10365930146465751826.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079395

/-! ## A079395.P11726965865124484382

`eq[1, ∑{e}[n, #]]^11`
-/

namespace A079395.P11726965865124484382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 11

end

end A079395.P11726965865124484382

namespace A079395

/-- `eq[1, ∑{e}[n, #]]^11` -/
def P11726965865124484382.Spec : Prop :=
  ∀ n, (P11726965865124484382.a n : ℤ) = A079395 (n + 1)

end A079395

/-!
# A079396: Ramanujan's tau function squared applied to primes.

The programs for A079396, there is no canonical definition to state claims against.
-/

/-! ## A079396.P4124142188814683754

`A076847(n+1)²`
-/

namespace A079396.P4124142188814683754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076847 (n + 1) ^ 2

end

end A079396.P4124142188814683754

/-! ## A079396.P5060785380845806559

`A000594(A000040(n+1))²`
-/

namespace A079396.P5060785380845806559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (A000040 (n + 1)).toNat ^ 2

end

end A079396.P5060785380845806559

/-! ## A079396.P6544846901571993125

`A249688(A000040(n+1))`
-/

namespace A079396.P6544846901571993125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249688 (A000040 (n + 1)).toNat

end

end A079396.P6544846901571993125

/-! ## A079396.P12870314841633024450

`A076847(1+n)^2`
-/

namespace A079396.P12870314841633024450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076847 (1 + n) ^ 2

end

end A079396.P12870314841633024450

/-! ## A079396.P17794535610442512591

`A278577(A024620(n+1))²`
-/

namespace A079396.P17794535610442512591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278577 (A024620 (n + 1)).toNat ^ 2

end

end A079396.P17794535610442512591

/-! ## A079396.P10052972460036582513

`A278577(A027883(n+1)+1)²`
-/

namespace A079396.P10052972460036582513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278577 (A027883 (n + 1) + 1).toNat ^ 2

end

end A079396.P10052972460036582513

/-! ## A079396.P12873574510776168278

`A000594(p?[xor(1, n)+1])²`
-/

namespace A079396.P12873574510776168278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) ^ 2

end

end A079396.P12873574510776168278

/-! ## A079396.P8238017866038447432

`A000594(p?[round(sqrt(n)+n)])²`
-/

namespace A079396.P8238017866038447432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n : ℝ) + (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat ^ 2

end

end A079396.P8238017866038447432

/-! ## A079396.P595714556915004285

`A000594(Δ[A007504(n)])²`
-/

namespace A079396.P595714556915004285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (n + 1) - f1 n).toNat ^ 2

end

end A079396.P595714556915004285

/-! ## A079396.P17124276831911856005

`A000594(A008578(n+2))²`
-/

namespace A079396.P17124276831911856005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (A008578 (n + 2)).toNat ^ 2

end

end A079396.P17124276831911856005

/-! ## A079396.P17116111732174374428

`A000594(A182986(n+2))²`
-/

namespace A079396.P17116111732174374428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (A182986 (n + 2)).toNat ^ 2

end

end A079396.P17116111732174374428

/-! ## A079396.P11643074713654350487

`A000594(record[A006530(n+2)])²`
-/

namespace A079396.P11643074713654350487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A079396.P11643074713654350487

/-! ## A079396.P11674394416947005786

`A000594(record[A020639(n+2)])²`
-/

namespace A079396.P11674394416947005786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A079396.P11674394416947005786

/-! ## A079396.P2874953864932162972

`A000594(A006093(n+1)+1)²`
-/

namespace A079396.P2874953864932162972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (A006093 (n + 1) + 1).toNat ^ 2

end

end A079396.P2874953864932162972

/-! ## A079396.P2985680823596827983

`A000594(A100484(n+1)/2)²`
-/

namespace A079396.P2985680823596827983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (SequenceMachineLib.roundAway ((A100484 (n + 1) : ℚ) / 2)).toNat ^ 2

end

end A079396.P2985680823596827983

/-! ## A079396.P18148284818291704495

`A000594(A272198(n+1)+A272197(n+1))²`
-/

namespace A079396.P18148284818291704495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (A272198 (n + 1) + A272197 (n + 1)).toNat ^ 2

end

end A079396.P18148284818291704495

/-! ## A079396.P6048828916323293512

`A000594(record[A014963(n+2)])²`
-/

namespace A079396.P6048828916323293512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A079396.P6048828916323293512

/-! ## A079396.P14608936103032996565

`A000594(record[A036262(n)])²`
-/

namespace A079396.P14608936103032996565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000594 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A079396.P14608936103032996565

/-!
# A079397: Smallest prime with memory = n.

The programs for A079397, there is no canonical definition to state claims against.
-/

/-! ## A079397.P7158968885799912111

`A000040(A179908(n+1))`
-/

namespace A079397.P7158968885799912111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A179908 (n + 1)).toNat

end

end A079397.P7158968885799912111

/-! ## A079397.P10681190913407977838

`A008578(A179908(n+1)+1)`
-/

namespace A079397.P10681190913407977838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A179908 (n + 1) + 1).toNat

end

end A079397.P10681190913407977838

/-! ## A079397.P6963826137376582857

`A182986(A179908(n+1)+1)`
-/

namespace A079397.P6963826137376582857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A179908 (n + 1) + 1).toNat

end

end A079397.P6963826137376582857

/-! ## A079397.P3501626850162355024

`A158611(A179908(n+1)+2)`
-/

namespace A079397.P3501626850162355024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A179908 (n + 1) + 2).toNat

end

end A079397.P3501626850162355024

/-! ## A079397.P17117850128419048176

`A073846(2*A179908(n+1))`
-/

namespace A079397.P17117850128419048176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A179908 (n + 1)).toNat

end

end A079397.P17117850128419048176

/-!
# A079398: a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(n) = a(n-3) + a(n-4) for n > 3.

The programs for A079398, the canonical program `A079398.P2434766597343284975` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079398 has offset 0).

The definition of A079398 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-3)+a(n-4)` (program `A079398.P2434766597343284975`, by `A079398.P2434766597343284975.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079398.P2434766597343284975

`a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079398

/-- `a(n-3)+a(n-4)` -/
def P2434766597343284975.Spec : Prop :=
  ∀ n, (P2434766597343284975.a n : ℤ) = A079398 n

theorem P2434766597343284975.correct : P2434766597343284975.Spec := by
  intro n
  simp only [A079398]

end A079398

/-! ## A079398.P8414512586649396585

`∑{#}[floor((n-1)/2), C(floor((n-#-1)/3), #)]`
-/

namespace A079398.P8414512586649396585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ⌊((n : ℤ) - (k : ℤ) - 1 : ℚ) / 3⌋.toNat k

end

end A079398.P8414512586649396585

namespace A079398

/-- `∑{#}[floor((n-1)/2), C(floor((n-#-1)/3), #)]` -/
def P8414512586649396585.Spec : Prop :=
  ∀ n, (P8414512586649396585.a n : ℤ) = A079398 n

end A079398

/-! ## A079398.P6176263442957686199

`a(n-1)-(a(n-5)-a(n-3))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A079398.P6176263442957686199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 1, 1] fun n a =>
  a (n - 1) - (a (n - 5) - a (n - 3))

end

end A079398.P6176263442957686199

namespace A079398

/-- `a(n-1)-(a(n-5)-a(n-3))` -/
def P6176263442957686199.Spec : Prop :=
  ∀ n, P6176263442957686199.a n = A079398 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6176263442957686199.correct : P6176263442957686199.Spec := by
  sequence_tactic Tactics.keepers_merged [A079398] [A079398.P6176263442957686199.a, A079398.P2434766597343284975.a] []

end A079398

/-! ## A079398.P299690178428741603

`A127838(n)+a(n-1)` with `a(0)=0`
-/

namespace A079398.P299690178428741603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A127838 n + a (n - 1)

end

end A079398.P299690178428741603

namespace A079398

/-- `A127838(n)+a(n-1)` -/
def P299690178428741603.Spec : Prop :=
  ∀ n, P299690178428741603.a n = A079398 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P299690178428741603.correct : P299690178428741603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079398] [A079398.P299690178428741603.a, A079398.P2434766597343284975.a] [A127838, A127838.P14786684091954905119.a]

end A079398

/-! ## A079398.P9330877351240411402

`∑[A127838(abs(1-n)+1)]`
-/

namespace A079398.P9330877351240411402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079398.P9330877351240411402

namespace A079398

/-- `∑[A127838(abs(1-n)+1)]` -/
def P9330877351240411402.Spec : Prop :=
  ∀ n, P9330877351240411402.a n = A079398 n

end A079398

/-! ## A079398.P10294834838746009363

`A017817(n+3)+Δ[A017817(n)]`
-/

namespace A079398.P10294834838746009363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (n + 3) + (f1 (n + 1) - f1 n)

end

end A079398.P10294834838746009363

namespace A079398

/-- `A017817(n+3)+Δ[A017817(n)]` -/
def P10294834838746009363.Spec : Prop :=
  ∀ n, P10294834838746009363.a n = A079398 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10294834838746009363.correct : P10294834838746009363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079398] [A079398.P10294834838746009363.f1, A079398.P10294834838746009363.a, A079398.P2434766597343284975.a] [A017817, A017817.P4242853834404923870.a]

end A079398

/-! ## A079398.P1705817076341783280

`A127838(n+2)+A017817(n+2)`
-/

namespace A079398.P1705817076341783280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (n + 2) + A017817 (n + 2)

end

end A079398.P1705817076341783280

namespace A079398

/-- `A127838(n+2)+A017817(n+2)` -/
def P1705817076341783280.Spec : Prop :=
  ∀ n, P1705817076341783280.a n = A079398 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1705817076341783280.correct : P1705817076341783280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079398] [A079398.P1705817076341783280.a, A079398.P2434766597343284975.a] [A017817, A017817.P4242853834404923870.a, A127838, A127838.P14786684091954905119.a]

end A079398

/-! ## A079398.P993377590957943850

`ogf((x+x^2+x^3)/(1-x^3-x^4))`
-/

namespace A079398.P993377590957943850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1] [1, 0, 0, -1, -1] n

end

end A079398.P993377590957943850

namespace A079398

/-- `ogf((x+x^2+x^3)/(1-x^3-x^4))` -/
def P993377590957943850.Spec : Prop :=
  ∀ n, P993377590957943850.a n = A079398 n

/-- Found by the tactic `generating_function`. -/
theorem P993377590957943850.correct : P993377590957943850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079398, Nat.add_sub_cancel, A079398.P993377590957943850.a, A079398.P2434766597343284975.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079398

/-! ## A079398.P13561754041241885412

`∑[A127838(n+1)]-A127838(n+1)`
-/

namespace A079398.P13561754041241885412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A127838 (n + 1)

end

end A079398.P13561754041241885412

namespace A079398

/-- `∑[A127838(n+1)]-A127838(n+1)` -/
def P13561754041241885412.Spec : Prop :=
  ∀ n, P13561754041241885412.a n = A079398 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13561754041241885412.correct : P13561754041241885412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079398] [A079398.P13561754041241885412.f1, A079398.P13561754041241885412.a, A079398.P2434766597343284975.a] [A127838, A127838.P14786684091954905119.a]

end A079398

/-! ## A079398.P14444274889373793687

`A123015(n+1)-(A123015(n)+A017817(n))`
-/

namespace A079398.P14444274889373793687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123015 (n + 1) - (A123015 n + A017817 n)

end

end A079398.P14444274889373793687

namespace A079398

/-- `A123015(n+1)-(A123015(n)+A017817(n))` -/
def P14444274889373793687.Spec : Prop :=
  ∀ n, P14444274889373793687.a n = A079398 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14444274889373793687.correct : P14444274889373793687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079398] [A079398.P14444274889373793687.a, A079398.P2434766597343284975.a] [A017817, A017817.P4242853834404923870.a, A123015, A123015.P12933470047903451631.a]

end A079398

/-!
# A079399: Number of dots in Braille representation of n.

The programs for A079399, the canonical program `A079399.P11744366608838967402` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079399 has offset 0).

The definition of A079399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079399.P11744366608838967402

`A000120(A121018(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079399

/-- `A000120(A121018(n))` -/
def P11744366608838967402.Spec : Prop :=
  ∀ n, P11744366608838967402.a n = A079399 n

theorem P11744366608838967402.correct : P11744366608838967402.Spec := by
  intro n
  simp only [A079399]

end A079399

/-! ## A079399.P1818971229588681477

`A000120(A121019(n))`
-/

namespace A079399.P1818971229588681477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A121019 n).toNat

end

end A079399.P1818971229588681477

namespace A079399

/-- `A000120(A121019(n))` -/
def P1818971229588681477.Spec : Prop :=
  ∀ n, P1818971229588681477.a n = A079399 n

end A079399

/-! ## A079399.P14592378270593755203

`A072283(n)-4`
-/

namespace A079399.P14592378270593755203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072283 n - 4

end

end A079399.P14592378270593755203

namespace A079399

/-- `A072283(n)-4` -/
def P14592378270593755203.Spec : Prop :=
  ∀ n, P14592378270593755203.a n = A079399 n

/-- Found by the tactic `unfold_references`. -/
theorem P14592378270593755203.correct : P14592378270593755203.Spec := by
  intro n
  simp only [A079399, Nat.add_sub_cancel, A079399.P14592378270593755203.a, A079399.P11744366608838967402.a, A000120, A000120.P2816527436160941581.a, A072283, A072283.P11466262856498811159.a, A121018, A121018.P9823339418205826963.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079399

/-! ## A079399.P887689466352705452

`A023446(A072283(n))`
-/

namespace A079399.P887689466352705452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A072283 n).toNat

end

end A079399.P887689466352705452

namespace A079399

/-- `A023446(A072283(n))` -/
def P887689466352705452.Spec : Prop :=
  ∀ n, P887689466352705452.a n = A079399 n

end A079399

/-! ## A079399.P3865881344885540803

`A023447(A072283(n)+1)`
-/

namespace A079399.P3865881344885540803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023447 (A072283 n + 1).toNat

end

end A079399.P3865881344885540803

namespace A079399

/-- `A023447(A072283(n)+1)` -/
def P3865881344885540803.Spec : Prop :=
  ∀ n, P3865881344885540803.a n = A079399 n

end A079399

/-! ## A079399.P1202385120017092461

`runs[fp[A079401(n)]]`
-/

namespace A079399.P1202385120017092461
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079401 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A079399.P1202385120017092461

namespace A079399

/-- `runs[fp[A079401(n)]]` -/
def P1202385120017092461.Spec : Prop :=
  ∀ n, (P1202385120017092461.a n : ℤ) = A079399 n

end A079399

