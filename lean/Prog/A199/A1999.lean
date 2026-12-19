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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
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
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A199900: Number of -n..n arrays x(0..4) of 5 elements with zero sum, and adjacent elements not both strictly positive and not both strictly negative.

The programs for A199900, the canonical program `A199900.P2997908510760987283` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199900 has offset 1).

The definition of A199900 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199900.P2581774467976622646

`ogf((33-6x-4x^2-2x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A199900.P2581774467976622646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [33, -6, -4, -2, 1] [1, -5, 10, -10, 5, -1] n

end

end A199900.P2581774467976622646

namespace A199900

/-- `ogf((33-6x-4x^2-2x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2581774467976622646.Spec : Prop :=
  ∀ n, P2581774467976622646.a n = A199900 (n + 1)

end A199900

/-! ## A199900.P2997908510760987283

`11/12*(n+1)^4+49/6*(n+1)^3+193/12*(n+1)²+41/6*(n+1)+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199900

/-- `11/12*(n+1)^4+49/6*(n+1)^3+193/12*(n+1)²+41/6*(n+1)+1` -/
def P2997908510760987283.Spec : Prop :=
  ∀ n, P2997908510760987283.a n = (A199900 (n + 1) : ℚ)

end A199900

/-! ## A199900.P9540839506953591054

`A199898(A167499(n+3))`
-/

namespace A199900.P9540839506953591054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199898 (A167499 (n + 3)).toNat

end

end A199900.P9540839506953591054

namespace A199900

/-- `A199898(A167499(n+3))` -/
def P9540839506953591054.Spec : Prop :=
  ∀ n, P9540839506953591054.a n = A199900 (n + 1)

end A199900

/-!
# A199901: Number of -n..n arrays x(0..5) of 6 elements with zero sum, and adjacent elements not both strictly positive and not both strictly negative.

The programs for A199901, the canonical program `A199901.P3317783827377987461` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199901 has offset 1).

The definition of A199901 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199901.P3317783827377987461

`ogf((75+83x-38x^2+10x^3+3x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199901

/-- `ogf((75+83x-38x^2+10x^3+3x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3317783827377987461.Spec : Prop :=
  ∀ n, P3317783827377987461.a n = A199901 (n + 1)

theorem P3317783827377987461.correct : P3317783827377987461.Spec := by
  intro n
  simp only [A199901, Nat.add_sub_cancel]

end A199901

/-! ## A199901.P9688903234105572086

`A199898(A167499(n+4)+1)`
-/

namespace A199901.P9688903234105572086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199898 (A167499 (n + 4) + 1).toNat

end

end A199901.P9688903234105572086

namespace A199901

/-- `A199898(A167499(n+4)+1)` -/
def P9688903234105572086.Spec : Prop :=
  ∀ n, P9688903234105572086.a n = A199901 (n + 1)

end A199901

/-!
# A199902: Number of -n..n arrays x(0..6) of 7 elements with zero sum, and adjacent elements not both strictly positive and not both strictly negative.

The programs for A199902, the canonical program `A199902.P12559165332101305314` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199902 has offset 1).

The definition of A199902 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199902.P12559165332101305314

`ogf((171+586x-67x^2-104x^3+25x^4-8x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199902

/-- `ogf((171+586x-67x^2-104x^3+25x^4-8x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P12559165332101305314.Spec : Prop :=
  ∀ n, P12559165332101305314.a n = A199902 (n + 1)

theorem P12559165332101305314.correct : P12559165332101305314.Spec := by
  intro n
  simp only [A199902, Nat.add_sub_cancel]

end A199902

/-! ## A199902.P13375886460313373380

`A199898(A167487(n+5))`
-/

namespace A199902.P13375886460313373380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199898 (A167487 (n + 5)).toNat

end

end A199902.P13375886460313373380

namespace A199902

/-- `A199898(A167487(n+5))` -/
def P13375886460313373380.Spec : Prop :=
  ∀ n, P13375886460313373380.a n = A199902 (n + 1)

end A199902

/-!
# A199903: Number of -2..2 arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199903, there is no canonical definition to state claims against.
-/

/-! ## A199903.P14265064712169869991

`A199909(∑[n+2])`
-/

namespace A199903.P14265064712169869991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199903.P14265064712169869991

/-! ## A199903.P3300110777601736383

`record[gcd(A055137(n), A199909(n+1))]`
-/

namespace A199903.P3300110777601736383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055137 n) (A199909 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199903.P3300110777601736383

/-! ## A199903.P2625667990950413496

`record[A199909(A000096(A028920(n)))]`
-/

namespace A199903.P2625667990950413496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A000096 (A028920 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199903.P2625667990950413496

/-! ## A199903.P2862141997675764615

`record[A199909(A000096(A033930(n)))]`
-/

namespace A199903.P2862141997675764615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A000096 (A033930 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199903.P2862141997675764615

/-! ## A199903.P8948301096667338356

`record[A199909(A000096(A023131(n+1)))]`
-/

namespace A199903.P8948301096667338356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A000096 (A023131 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199903.P8948301096667338356

/-!
# A199904: Number of -3..3 arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199904, there is no canonical definition to state claims against.
-/

/-! ## A199904.P16758710282849070879

`A199909(∑[n+3]+1)`
-/

namespace A199904.P16758710282849070879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199904.P16758710282849070879

/-! ## A199904.P6844100194346345764

`record[A199909(A034856(A020986(n)))]`
-/

namespace A199904.P6844100194346345764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A034856 (A020986 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199904.P6844100194346345764

/-! ## A199904.P5849287977102811592

`record[A199909(A198464(n+1))]`
-/

namespace A199904.P5849287977102811592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199904.P5849287977102811592

/-!
# A199905: Number of -4..4 arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199905, there is no canonical definition to state claims against.
-/

/-! ## A199905.P16130153490316643782

`A199909(∑[n+3]+n+4)`
-/

namespace A199905.P16130153490316643782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 4))

end

end A199905.P16130153490316643782

/-!
# A199906: Number of -5..5 arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199906, there is no canonical definition to state claims against.
-/

/-! ## A199906.P896275060543938472

`A199909(A046691(n+3))`
-/

namespace A199906.P896275060543938472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A046691 (n + 3)).toNat

end

end A199906.P896275060543938472

/-!
# A199907: Number of -6..6 arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199907, there is no canonical definition to state claims against.
-/

/-! ## A199907.P11376123219109223543

`A199909(A052905(n+3))`
-/

namespace A199907.P11376123219109223543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A052905 (n + 3)).toNat

end

end A199907.P11376123219109223543

/-!
# A199908: Number of -7..7 arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199908, there is no canonical definition to state claims against.
-/

/-! ## A199908.P4452495237361437461

`A199909(A055999(n+4))`
-/

namespace A199908.P4452495237361437461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A055999 (n + 4)).toNat

end

end A199908.P4452495237361437461

/-!
# A199909: T(n,k)=Number of -k..k arrays x(0..n-1) of n elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199909, there is no canonical definition to state claims against.
-/

/-! ## A199909.P9950184807194206522

`A126305(A019538(n+1))*A308500(n)`
-/

namespace A199909.P9950184807194206522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126305 (A019538 (n + 1)).toNat * A308500 n

end

end A199909.P9950184807194206522

/-! ## A199909.P7822237724808584889

`A076984(A080786(n+1)^A205122(n+1))`
-/

namespace A199909.P7822237724808584889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076984 (SequenceMachineLib.roundAway ((A080786 (n + 1) : ℚ) ^ (A205122 (n + 1) : ℤ))).toNat

end

end A199909.P7822237724808584889

/-!
# A199910: Number of -n..n arrays x(0..2) of 3 elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199910, the canonical program `A199910.P7269308452235231587` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199910 has offset 1).

The definition of A199910 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199910.P9766264590498040966

`ogf((6+6x^2)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A199910.P9766264590498040966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 0, 6] [1, -2, 1, -1, 2, -1] n

end

end A199910.P9766264590498040966

namespace A199910

/-- `ogf((6+6x^2)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P9766264590498040966.Spec : Prop :=
  ∀ n, P9766264590498040966.a n = A199910 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9766264590498040966.correct : P9766264590498040966.Spec := by
  sequence_tactic Tactics.keepers_merged [A199910] [A199910.P9766264590498040966.a, A199910.P7269308452235231587.f2, A199910.P7269308452235231587.f1, A199910.P7269308452235231587.a] []

end A199910

/-! ## A199910.P9481813156537436275

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=6, a(1)=12, a(2)=24, a(3)=42, a(4)=60`
-/

namespace A199910.P9481813156537436275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 12, 24, 42, 60] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A199910.P9481813156537436275

namespace A199910

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P9481813156537436275.Spec : Prop :=
  ∀ n, P9481813156537436275.a n = A199910 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9481813156537436275.correct : P9481813156537436275.Spec := by
  sequence_tactic Tactics.keepers_merged [A199910] [A199910.P9481813156537436275.a, A199910.P7269308452235231587.f2, A199910.P7269308452235231587.f1, A199910.P7269308452235231587.a] []

end A199910

/-! ## A199910.P7269308452235231587

`∑[∑[lcm(6, 1-n%3)]]`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199910

/-- `∑[∑[lcm(6, 1-n%3)]]` -/
def P7269308452235231587.Spec : Prop :=
  ∀ n, (P7269308452235231587.a n : ℤ) = A199910 (n + 1)

theorem P7269308452235231587.correct : P7269308452235231587.Spec := by
  intro n
  simp only [A199910, Nat.add_sub_cancel]

end A199910

/-! ## A199910.P4663827957439789916

`∑[6*ceil(Δ[n²]/3)]`
-/

namespace A199910.P4663827957439789916
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ⌈((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199910.P4663827957439789916

namespace A199910

/-- `∑[6*ceil(Δ[n²]/3)]` -/
def P4663827957439789916.Spec : Prop :=
  ∀ n, P4663827957439789916.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P593247028579207812

`∑[a(n-3)+12]` with `a(0)=6, a(1)=6, a(2)=12`
-/

namespace A199910.P593247028579207812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 6, 12] fun n f1 =>
  f1 (n - 3) + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199910.P593247028579207812

namespace A199910

/-- `∑[a(n-3)+12]` -/
def P593247028579207812.Spec : Prop :=
  ∀ n, (P593247028579207812.a n : ℤ) = A199910 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P593247028579207812.correct : P593247028579207812.Spec := by
  sequence_tactic Tactics.keepers_merged [A199910] [A199910.P593247028579207812.f1, A199910.P593247028579207812.a, A199910.P7269308452235231587.f2, A199910.P7269308452235231587.f1, A199910.P7269308452235231587.a] []

end A199910

/-! ## A199910.P15985509672404378733

`∑[∑[floor(a(n-3))]]` with `a(0)=6, a(1)=0, a(2)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A199910.P15985509672404378733
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6, 0, 6] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199910.P15985509672404378733

namespace A199910

/-- `∑[∑[floor(a(n-3))]]` -/
def P15985509672404378733.Spec : Prop :=
  ∀ n, (P15985509672404378733.a n : ℤ) = A199910 (n + 1)

end A199910

/-! ## A199910.P6053944716533235696

`6*∑[∑[(1-n)²%3]]`
-/

namespace A199910.P6053944716533235696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((1 - (n : ℤ)) ^ 2) 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199910.P6053944716533235696

namespace A199910

/-- `6*∑[∑[(1-n)²%3]]` -/
def P6053944716533235696.Spec : Prop :=
  ∀ n, P6053944716533235696.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P18329619138538345048

`6*∑[∑[1-∑[n]%3]]`
-/

namespace A199910.P18329619138538345048
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((∑ j ∈ Finset.range (n + 1), f3 j) % 3 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199910.P18329619138538345048

namespace A199910

/-- `6*∑[∑[1-∑[n]%3]]` -/
def P18329619138538345048.Spec : Prop :=
  ∀ n, P18329619138538345048.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P2826520720696464741

`a(n-3)+12*n` with `a(0)=6, a(1)=12, a(2)=24`
-/

namespace A199910.P2826520720696464741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6, 12, 24] fun n a =>
  a (n - 3) + 12 * n

end

end A199910.P2826520720696464741

namespace A199910

/-- `a(n-3)+12*n` -/
def P2826520720696464741.Spec : Prop :=
  ∀ n, (P2826520720696464741.a n : ℤ) = A199910 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2826520720696464741.correct : P2826520720696464741.Spec := by
  sequence_tactic Tactics.keepers_merged [A199910] [A199910.P2826520720696464741.a, A199910.P7269308452235231587.f2, A199910.P7269308452235231587.f1, A199910.P7269308452235231587.a] []

end A199910

/-! ## A199910.P3833223566434768837

`6*ceil((n+3)/(3*acot(n)))`
-/

namespace A199910.P3833223566434768837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ⌈(n + 3 : ℝ) / (3 * SequenceMachineLib.acot (n : ℝ))⌉

end

end A199910.P3833223566434768837

namespace A199910

/-- `6*ceil((n+3)/(3*acot(n)))` -/
def P3833223566434768837.Spec : Prop :=
  ∀ n, P3833223566434768837.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P15688236066062939011

`6*ceil(2/3*C(n+2, 2))`
-/

namespace A199910.P15688236066062939011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ⌈(2 : ℚ) / 3 * (Nat.choose (n + 2) 2 : ℚ)⌉

end

end A199910.P15688236066062939011

namespace A199910

/-- `6*ceil(2/3*C(n+2, 2))` -/
def P15688236066062939011.Spec : Prop :=
  ∀ n, P15688236066062939011.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P11497290574188026256

`6*round(2/3*C(n+2, 2))`
-/

namespace A199910.P11497290574188026256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * SequenceMachineLib.roundAway ((2 : ℚ) / 3 * (Nat.choose (n + 2) 2 : ℚ))

end

end A199910.P11497290574188026256

namespace A199910

/-- `6*round(2/3*C(n+2, 2))` -/
def P11497290574188026256.Spec : Prop :=
  ∀ n, P11497290574188026256.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P13877617169984017895

`6*∑[∑[a(n-3)²]]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A199910.P13877617169984017895
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  f2 (n - 3) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199910.P13877617169984017895

namespace A199910

/-- `6*∑[∑[a(n-3)²]]` -/
def P13877617169984017895.Spec : Prop :=
  ∀ n, (P13877617169984017895.a n : ℤ) = A199910 (n + 1)

end A199910

/-! ## A199910.P17808771842326832651

`∑[∑[a(n-3)²/6]]` with `a(0)=6, a(1)=0, a(2)=6`
-/

namespace A199910.P17808771842326832651
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [6, 0, 6] fun n f2 =>
  f2 (n - 3) ^ 2 / 6

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199910.P17808771842326832651

namespace A199910

/-- `∑[∑[a(n-3)²/6]]` -/
def P17808771842326832651.Spec : Prop :=
  ∀ n, P17808771842326832651.a n = (A199910 (n + 1) : ℚ)

end A199910

/-! ## A199910.P4316650189932875446

`3*∑[∑[ceil(a(n-3))]]` with `a(0)=2, a(1)=0, a(2)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A199910.P4316650189932875446
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199910.P4316650189932875446

namespace A199910

/-- `3*∑[∑[ceil(a(n-3))]]` -/
def P4316650189932875446.Spec : Prop :=
  ∀ n, (P4316650189932875446.a n : ℤ) = A199910 (n + 1)

end A199910

/-! ## A199910.P10156256587767794179

`6*ceil(cot(3/∑[2*(n+1)]))`
-/

namespace A199910.P10156256587767794179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ⌈Real.cot (3 / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) : ℝ)⌉

end

end A199910.P10156256587767794179

namespace A199910

/-- `6*ceil(cot(3/∑[2*(n+1)]))` -/
def P10156256587767794179.Spec : Prop :=
  ∀ n, P10156256587767794179.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P15240524282734059667

`6*record[floor(((2-n)²+n)/3)]`
-/

namespace A199910.P15240524282734059667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 - (n : ℤ)) ^ 2 + (n : ℤ) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199910.P15240524282734059667

namespace A199910

/-- `6*record[floor(((2-n)²+n)/3)]` -/
def P15240524282734059667.Spec : Prop :=
  ∀ n, P15240524282734059667.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P12485303772009994237

`6*floor((record[(n-2)²]-n)/3)`
-/

namespace A199910.P12485303772009994237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ) : ℚ) / 3⌋

end

end A199910.P12485303772009994237

namespace A199910

/-- `6*floor((record[(n-2)²]-n)/3)` -/
def P12485303772009994237.Spec : Prop :=
  ∀ n, P12485303772009994237.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P6974237315006861757

`6*round(record[n²/3-(n-1)])`
-/

namespace A199910.P6974237315006861757
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 3 - ((n : ℤ) - 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A199910.P6974237315006861757

namespace A199910

/-- `6*round(record[n²/3-(n-1)])` -/
def P6974237315006861757.Spec : Prop :=
  ∀ n, P6974237315006861757.a n = A199910 (n + 1)

end A199910

/-! ## A199910.P110520625468032573

`6*round((n+1)/sin(3/(n+2)))`
-/

namespace A199910.P110520625468032573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * SequenceMachineLib.roundAway ((n + 1 : ℝ) / Real.sin (3 / (n + 2 : ℚ) : ℝ))

end

end A199910.P110520625468032573

namespace A199910

/-- `6*round((n+1)/sin(3/(n+2)))` -/
def P110520625468032573.Spec : Prop :=
  ∀ n, P110520625468032573.a n = A199910 (n + 1)

end A199910

/-!
# A199911: Number of -n..n arrays x(0..3) of 4 elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199911, the canonical program `A199911.P12373499601097303673` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199911 has offset 1).

The definition of A199911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199911.P12373499601097303673

`ogf((8+16x+48x^2+56x^3+56x^4+48x^5+16x^6+8x^7)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199911

/-- `ogf((8+16x+48x^2+56x^3+56x^4+48x^5+16x^6+8x^7)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))` -/
def P12373499601097303673.Spec : Prop :=
  ∀ n, P12373499601097303673.a n = A199911 (n + 1)

theorem P12373499601097303673.correct : P12373499601097303673.Spec := by
  intro n
  simp only [A199911, Nat.add_sub_cancel]

end A199911

/-! ## A199911.P16569406442838888678

`A199909(A055999(n)+10)`
-/

namespace A199911.P16569406442838888678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A055999 n + 10).toNat

end

end A199911.P16569406442838888678

namespace A199911

/-- `A199909(A055999(n)+10)` -/
def P16569406442838888678.Spec : Prop :=
  ∀ n, P16569406442838888678.a n = A199911 (n + 1)

end A199911

/-!
# A199912: Number of -n..n arrays x(0..4) of 5 elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199912, the canonical program `A199912.P5009253182364302643` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199912 has offset 1).

The definition of A199912 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199912.P5009253182364302643

`ogf((14+68x+174x^2+492x^3+760x^4+664x^5+760x^6+492x^7+174x^8+68x^9+14x^10)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199912

/-- `ogf((14+68x+174x^2+492x^3+760x^4+664x^5+760x^6+492x^7+174x^8+68x^9+14x^10)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))` -/
def P5009253182364302643.Spec : Prop :=
  ∀ n, P5009253182364302643.a n = A199912 (n + 1)

theorem P5009253182364302643.correct : P5009253182364302643.Spec := by
  intro n
  simp only [A199912, Nat.add_sub_cancel]

end A199912

/-! ## A199912.P2015949330125277512

`A199909(A167499(n+3))`
-/

namespace A199912.P2015949330125277512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A167499 (n + 3)).toNat

end

end A199912.P2015949330125277512

namespace A199912

/-- `A199909(A167499(n+3))` -/
def P2015949330125277512.Spec : Prop :=
  ∀ n, P2015949330125277512.a n = A199912 (n + 1)

end A199912

/-!
# A199913: Number of -n..n arrays x(0..5) of 6 elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199913, there is no canonical definition to state claims against.
-/

/-! ## A199913.P7316664550234923659

`A199909(A166136(n+4))`
-/

namespace A199913.P7316664550234923659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A166136 (n + 4)).toNat

end

end A199913.P7316664550234923659

/-!
# A199914: Number of -n..n arrays x(0..6) of 7 elements with zero sum, and adjacent elements not equal modulo three (with -1 modulo 3 = 2).

The programs for A199914, there is no canonical definition to state claims against.
-/

/-! ## A199914.P17574571874175080545

`A199909(A167499(n+5)+2)`
-/

namespace A199914.P17574571874175080545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199909 (A167499 (n + 5) + 2).toNat

end

end A199914.P17574571874175080545

/-!
# A199916: Triangle T(n,k) = coefficient of x^n in expansion of ((2-2*cos(x))/x)^k = Sum_{n>=k} T(n,k) * x^n * (2*k)!/(n+k)!.

The programs for A199916, there is no canonical definition to state claims against.
-/

/-! ## A199916.P15489778713813127535

`T(n-1,k-1)-(col(n)+1)*(col(n)+1)*T(n-2,k)` with `a(0)=1`
-/

namespace A199916.P15489778713813127535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - ((SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triCol n + 1) : ℤ) * SequenceMachineLib.triUp2 a n

end

end A199916.P15489778713813127535

/-! ## A199916.P7107860622919855826

`A060081(n)%A167132(A123438(n+1))`
-/

namespace A199916.P7107860622919855826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060081 n) (A167132 (A123438 (n + 1)).toNat)

end

end A199916.P7107860622919855826

/-! ## A199916.P16906930671471819343

`A060081(A184955(A003188(n))+n)`
-/

namespace A199916.P16906930671471819343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060081 (A184955 (A003188 n).toNat + (n : ℤ)).toNat

end

end A199916.P16906930671471819343

/-! ## A199916.P14409592470243196417

`A060081(n)-A184955(A003188(n))`
-/

namespace A199916.P14409592470243196417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060081 n - A184955 (A003188 n).toNat

end

end A199916.P14409592470243196417

/-! ## A199916.P861853338315703548

`A060081(n)^A060523(A060523(n))`
-/

namespace A199916.P861853338315703548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060081 n : ℚ) ^ (A060523 (A060523 n).toNat : ℤ)

end

end A199916.P861853338315703548

/-!
# A199918: Expansion of false theta series variation of Euler's pentagonal number series in powers of x.

The programs for A199918, the canonical program `A199918.P12463137671005930238` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199918 has offset 0).

The definition of A199918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199918.P12463137671005930238

`A178902(n)%2`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A199918

/-- `A178902(n)%2` -/
def P12463137671005930238.Spec : Prop :=
  ∀ n, P12463137671005930238.a n = A199918 n

theorem P12463137671005930238.correct : P12463137671005930238.Spec := by
  intro n
  simp only [A199918]

end A199918

/-! ## A199918.P13105885858055331577

`(-1)^n*A080332(n)%2`
-/

namespace A199918.P13105885858055331577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * Int.tmod (A080332 n) 2

end

end A199918.P13105885858055331577

namespace A199918

/-- `(-1)^n*A080332(n)%2` -/
def P13105885858055331577.Spec : Prop :=
  ∀ n, P13105885858055331577.a n = A199918 n

end A199918

/-! ## A199918.P17296135157289635167

`(A033999(n)*A080332(n))%2`
-/

namespace A199918.P17296135157289635167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033999 n * A080332 n) 2

end

end A199918.P17296135157289635167

namespace A199918

/-- `(A033999(n)*A080332(n))%2` -/
def P17296135157289635167.Spec : Prop :=
  ∀ n, P17296135157289635167.a n = A199918 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17296135157289635167.correct : P17296135157289635167.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199918] [A199918.P17296135157289635167.a, A199918.P12463137671005930238.a] []

end A199918

/-! ## A199918.P14913118787839771687

`(A010815(n)*A133079(n))%2`
-/

namespace A199918.P14913118787839771687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010815 n * A133079 n) 2

end

end A199918.P14913118787839771687

namespace A199918

/-- `(A010815(n)*A133079(n))%2` -/
def P14913118787839771687.Spec : Prop :=
  ∀ n, P14913118787839771687.a n = A199918 n

/-- Found by the tactic `unfold_references`. -/
theorem P14913118787839771687.correct : P14913118787839771687.Spec := by
  intro n
  simp only [A199918, Nat.add_sub_cancel, A199918.P14913118787839771687.a, A199918.P12463137671005930238.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A133079, A133079.P11579559650557007468.a, A178902, A178902.P11492977343960863518.a, A078616, A078616.P11557008643438510974.a, A080332, A080332.P12047644629895740680.a, A116916, A116916.P8000741087611387261.a, A007877, A007877.P13957624937217873679.a, A010816, A010816.P9990213171636561186.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, A198954, A198954.P2690440958221023727.a, A374157, A374157.P5715907988378515051.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A199918

/-! ## A199918.P10616422862390901344

`A121373(n)*A097807(3*n)`
-/

namespace A199918.P10616422862390901344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 n * A097807 (3 * n)

end

end A199918.P10616422862390901344

namespace A199918

/-- `A121373(n)*A097807(3*n)` -/
def P10616422862390901344.Spec : Prop :=
  ∀ n, P10616422862390901344.a n = A199918 n

end A199918

/-! ## A199918.P14658342715771851187

`A033999(A342639(3*n))*A121373(n)`
-/

namespace A199918.P14658342715771851187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A342639 (3 * n)).toNat * A121373 n

end

end A199918.P14658342715771851187

namespace A199918

/-- `A033999(A342639(3*n))*A121373(n)` -/
def P14658342715771851187.Spec : Prop :=
  ∀ n, P14658342715771851187.a n = A199918 n

end A199918

/-! ## A199918.P11838114388740851998

`A010815(n)*A117440(3*n)`
-/

namespace A199918.P11838114388740851998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A117440 (3 * n)

end

end A199918.P11838114388740851998

namespace A199918

/-- `A010815(n)*A117440(3*n)` -/
def P11838114388740851998.Spec : Prop :=
  ∀ n, P11838114388740851998.a n = A199918 n

end A199918

/-! ## A199918.P516105724570791017

`A121373(n)*A130595(3*n)`
-/

namespace A199918.P516105724570791017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 n * A130595 (3 * n)

end

end A199918.P516105724570791017

namespace A199918

/-- `A121373(n)*A130595(3*n)` -/
def P516105724570791017.Spec : Prop :=
  ∀ n, P516105724570791017.a n = A199918 n

end A199918

/-! ## A199918.P18314862661287382587

`A121373(n)/A066170(3*n)`
-/

namespace A199918.P18314862661287382587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121373 n : ℚ) / (A066170 (3 * n) : ℚ)

end

end A199918.P18314862661287382587

namespace A199918

/-- `A121373(n)/A066170(3*n)` -/
def P18314862661287382587.Spec : Prop :=
  ∀ n, P18314862661287382587.a n = (A199918 n : ℚ)

end A199918

/-! ## A199918.P6165581976494289045

`A010815(n)*A117568(A008585(n))`
-/

namespace A199918.P6165581976494289045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A117568 (A008585 n).toNat

end

end A199918.P6165581976494289045

namespace A199918

/-- `A010815(n)*A117568(A008585(n))` -/
def P6165581976494289045.Spec : Prop :=
  ∀ n, P6165581976494289045.a n = A199918 n

end A199918

/-! ## A199918.P5156924715295333573

`A033999(n)*A143062(n)`
-/

namespace A199918.P5156924715295333573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A143062 n

end

end A199918.P5156924715295333573

namespace A199918

/-- `A033999(n)*A143062(n)` -/
def P5156924715295333573.Spec : Prop :=
  ∀ n, P5156924715295333573.a n = A199918 n

end A199918

/-! ## A199918.P16801874658769614951

`A133985(n)*A143062(n)`
-/

namespace A199918.P16801874658769614951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133985 n * A143062 n

end

end A199918.P16801874658769614951

namespace A199918

/-- `A133985(n)*A143062(n)` -/
def P16801874658769614951.Spec : Prop :=
  ∀ n, P16801874658769614951.a n = A199918 n

end A199918

/-! ## A199918.P2202481168778313094

`A010815(n)*A121373(n)*A143062(n)`
-/

namespace A199918.P2202481168778313094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A121373 n * A143062 n

end

end A199918.P2202481168778313094

namespace A199918

/-- `A010815(n)*A121373(n)*A143062(n)` -/
def P2202481168778313094.Spec : Prop :=
  ∀ n, P2202481168778313094.a n = A199918 n

end A199918

/-! ## A199918.P4001559454602148358

`A010815(A026838(val(n+1, 2)+1))*A143062(n)`
-/

namespace A199918.P4001559454602148358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A026838 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat * A143062 n

end

end A199918.P4001559454602148358

namespace A199918

/-- `A010815(A026838(val(n+1, 2)+1))*A143062(n)` -/
def P4001559454602148358.Spec : Prop :=
  ∀ n, P4001559454602148358.a n = A199918 n

end A199918

/-!
# A199920: Number of ways to write n = p+k with p, p+6, 6k-1 and 6k+1 all prime.

The programs for A199920, there is no canonical definition to state claims against.
-/

/-! ## A199920.P8741066402662471195

`A347440(A118053(n+2))+A347440(n+1)`
-/

namespace A199920.P8741066402662471195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347440 (A118053 (n + 2)).toNat + A347440 (n + 1)

end

end A199920.P8741066402662471195

/-! ## A199920.P8269341673701519167

`A306433(n)%A258056(A080616(n))`
-/

namespace A199920.P8269341673701519167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306433 n) (A258056 (A080616 n).toNat)

end

end A199920.P8269341673701519167

/-! ## A199920.P14877910610210000951

`and(A064570(A064651(n)), A306433(n))`
-/

namespace A199920.P14877910610210000951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A064570 (A064651 n).toNat) (A306433 n)

end

end A199920.P14877910610210000951

/-! ## A199920.P12100180888577969679

`A066520(A117144(n)^A001055(n+1))`
-/

namespace A199920.P12100180888577969679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066520 (SequenceMachineLib.roundAway ((A117144 n : ℚ) ^ (A001055 (n + 1) : ℤ))).toNat

end

end A199920.P12100180888577969679

/-! ## A199920.P2788645590700692508

`A077196(A046156(n+2))%A053262(n)`
-/

namespace A199920.P2788645590700692508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077196 (A046156 (n + 2)).toNat) (A053262 n)

end

end A199920.P2788645590700692508

/-!
# A199922: Table read by rows, T(0,0) = 1 and for n>0, 0<=k<=3^(n-1) T(n,k) = gcd(k,3^(n-1)).

The programs for A199922, there is no canonical definition to state claims against.
-/

/-! ## A199922.P147057512500352391

`gcd(9, A186422(A029988(n+1)))`
-/

namespace A199922.P147057512500352391
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 9 (A186422 (A029988 (n + 1)).toNat)

end

end A199922.P147057512500352391

/-! ## A199922.P2336846036836083562

`gcd(A140303(n), A336988(3*n+5))`
-/

namespace A199922.P2336846036836083562
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A140303 n) (A336988 (3 * n + 5))

end

end A199922.P2336846036836083562

/-! ## A199922.P4871181511835523149

`A038500(A038754(n)-A039265(n+1))`
-/

namespace A199922.P4871181511835523149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (A038754 n - A039265 (n + 1)).toNat

end

end A199922.P4871181511835523149

/-! ## A199922.P5311568303566501007

`A037257(and(A084517(n), A118345(n)))`
-/

namespace A199922.P5311568303566501007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037257 (Int.land (A084517 n) (A118345 n)).toNat

end

end A199922.P5311568303566501007

/-!
# A199923: a(n) = Sum_{k=0..3^(n-1)} gcd(k,3^(n-1)) for n > 0 and a(0) = 1.

The programs for A199923, the canonical program `A199923.P9497337048874343343` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199923 has offset 0).

The definition of A199923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199923.P9497337048874343343

`ogf((1-4x+5x^2)/(1-6x+9x^2))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199923

/-- `ogf((1-4x+5x^2)/(1-6x+9x^2))` -/
def P9497337048874343343.Spec : Prop :=
  ∀ n, P9497337048874343343.a n = A199923 n

theorem P9497337048874343343.correct : P9497337048874343343.Spec := by
  intro n
  simp only [A199923]

end A199923

/-! ## A199923.P3869690197191336878

`ceil((n+2)*Δ[3^(n-2)])`
-/

namespace A199923.P3869690197191336878
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 2 : ℚ) * (f1 (n + 1) - f1 n)⌉

end

end A199923.P3869690197191336878

namespace A199923

/-- `ceil((n+2)*Δ[3^(n-2)])` -/
def P3869690197191336878.Spec : Prop :=
  ∀ n, P3869690197191336878.a n = A199923 n

end A199923

/-! ## A199923.P16083709297406478299

`3*a(n-1)*ratio[n+1]` with `a(0)=1, a(1)=2`
-/

namespace A199923.P16083709297406478299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 * (a (n - 1) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ)))

end

end A199923.P16083709297406478299

namespace A199923

/-- `3*a(n-1)*ratio[n+1]` -/
def P16083709297406478299.Spec : Prop :=
  ∀ n, P16083709297406478299.a n = (A199923 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16083709297406478299.correct : P16083709297406478299.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199923, Nat.add_sub_cancel, A199923.P16083709297406478299.f1, A199923.P16083709297406478299.a, A199923.P9497337048874343343.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199923

/-! ## A199923.P11519858946979553063

`(3+3/(n+1))*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A199923.P11519858946979553063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 + 3 / (n + 1 : ℚ)) * a (n - 1)

end

end A199923.P11519858946979553063

namespace A199923

/-- `(3+3/(n+1))*a(n-1)` -/
def P11519858946979553063.Spec : Prop :=
  ∀ n, P11519858946979553063.a n = (A199923 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11519858946979553063.correct : P11519858946979553063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199923, Nat.add_sub_cancel, A199923.P11519858946979553063.a, A199923.P9497337048874343343.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199923

/-! ## A199923.P15609205495836335825

`A025192(n)+2*A027471(A028310(n))`
-/

namespace A199923.P15609205495836335825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n + 2 * A027471 (A028310 n).toNat

end

end A199923.P15609205495836335825

namespace A199923

/-- `A025192(n)+2*A027471(A028310(n))` -/
def P15609205495836335825.Spec : Prop :=
  ∀ n, P15609205495836335825.a n = A199923 n

end A199923

/-! ## A199923.P12628372017354775139

`round(A120926(n+1)/2)`
-/

namespace A199923.P12628372017354775139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A120926 (n + 1) : ℚ) / 2)

end

end A199923.P12628372017354775139

namespace A199923

/-- `round(A120926(n+1)/2)` -/
def P12628372017354775139.Spec : Prop :=
  ∀ n, P12628372017354775139.a n = A199923 n

end A199923

/-! ## A199923.P12067031075421860999

`ceil((n+2)*4*3^(n-2))/A000032(C(2, n+2))`
-/

namespace A199923.P12067031075421860999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(n + 2 : ℚ) * (4 * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ))⌉ : ℚ) / (A000032 (Nat.choose 2 (n + 2)) : ℚ)

end

end A199923.P12067031075421860999

namespace A199923

/-- `ceil((n+2)*4*3^(n-2))/A000032(C(2, n+2))` -/
def P12067031075421860999.Spec : Prop :=
  ∀ n, P12067031075421860999.a n = (A199923 n : ℚ)

end A199923

/-! ## A199923.P18137072901287568989

`A120926(n+1)/A040000(n)`
-/

namespace A199923.P18137072901287568989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120926 (n + 1) : ℚ) / (A040000 n : ℚ)

end

end A199923.P18137072901287568989

namespace A199923

/-- `A120926(n+1)/A040000(n)` -/
def P18137072901287568989.Spec : Prop :=
  ∀ n, P18137072901287568989.a n = (A199923 n : ℚ)

end A199923

/-! ## A199923.P2435687262456424538

`A120926(n+1)/A036453(n+1)`
-/

namespace A199923.P2435687262456424538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120926 (n + 1) : ℚ) / (A036453 (n + 1) : ℚ)

end

end A199923.P2435687262456424538

namespace A199923

/-- `A120926(n+1)/A036453(n+1)` -/
def P2435687262456424538.Spec : Prop :=
  ∀ n, P2435687262456424538.a n = (A199923 n : ℚ)

end A199923

/-! ## A199923.P3318236301292890684

`A167682(n)-2*A027471(n+1)`
-/

namespace A199923.P3318236301292890684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167682 n - 2 * A027471 (n + 1)

end

end A199923.P3318236301292890684

namespace A199923

/-- `A167682(n)-2*A027471(n+1)` -/
def P3318236301292890684.Spec : Prop :=
  ∀ n, P3318236301292890684.a n = A199923 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3318236301292890684.correct : P3318236301292890684.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199923, Nat.add_sub_cancel, A199923.P3318236301292890684.a, A199923.P9497337048874343343.a, A027471, A027471.P8490952223029099495.a, A167682, A167682.P8810433178756319471.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -4, 5] [1, -6, 9] [1] [1, -6, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 5] [1, -6, 9] [1] [1, -6, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199923

/-! ## A199923.P4563302892777799728

`gcd(A120926(n+1), A159715(n+2))`
-/

namespace A199923.P4563302892777799728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A120926 (n + 1)) (A159715 (n + 2))

end

end A199923.P4563302892777799728

namespace A199923

/-- `gcd(A120926(n+1), A159715(n+2))` -/
def P4563302892777799728.Spec : Prop :=
  ∀ n, (P4563302892777799728.a n : ℤ) = A199923 n

end A199923

/-! ## A199923.P6863015418991222505

`2/A157532(n+1)²*A288834(n+1)`
-/

namespace A199923.P6863015418991222505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A157532 (n + 1) ^ 2 : ℚ) * (A288834 (n + 1) : ℚ)

end

end A199923.P6863015418991222505

namespace A199923

/-- `2/A157532(n+1)²*A288834(n+1)` -/
def P6863015418991222505.Spec : Prop :=
  ∀ n, P6863015418991222505.a n = (A199923 n : ℚ)

end A199923

/-! ## A199923.P15193008881506503605

`A064017(n+1)/A027471(n+2)*A027261(n)`
-/

namespace A199923.P15193008881506503605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064017 (n + 1) : ℚ) / (A027471 (n + 2) : ℚ) * (A027261 n : ℚ)

end

end A199923.P15193008881506503605

namespace A199923

/-- `A064017(n+1)/A027471(n+2)*A027261(n)` -/
def P15193008881506503605.Spec : Prop :=
  ∀ n, P15193008881506503605.a n = (A199923 n : ℚ)

end A199923

/-! ## A199923.P2741033395592613397

`round(cosh(log(ceil(4*(n+2)*3^(n-2)))))`
-/

namespace A199923.P2741033395592613397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (⌈4 * ((n + 2 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ))⌉ : ℝ)))

end

end A199923.P2741033395592613397

namespace A199923

/-- `round(cosh(log(ceil(4*(n+2)*3^(n-2)))))` -/
def P2741033395592613397.Spec : Prop :=
  ∀ n, P2741033395592613397.a n = A199923 n

end A199923

/-! ## A199923.P13002141164600075472

`A193731(∑[n]+1)`
-/

namespace A199923.P13002141164600075472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193731 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199923.P13002141164600075472

namespace A199923

/-- `A193731(∑[n]+1)` -/
def P13002141164600075472.Spec : Prop :=
  ∀ n, P13002141164600075472.a n = A199923 n

end A199923

/-! ## A199923.P3592957797237716616

`A209998(A212342(n+1))`
-/

namespace A199923.P3592957797237716616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209998 (A212342 (n + 1)).toNat

end

end A199923.P3592957797237716616

namespace A199923

/-- `A209998(A212342(n+1))` -/
def P3592957797237716616.Spec : Prop :=
  ∀ n, P3592957797237716616.a n = A199923 n

end A199923

/-!
# A199925: Number of sequences of n coin flips that win on the last flip, if the sequence of flips ends with (0,0,1,1).

The programs for A199925, the canonical program `A199925.P3948976962439719299` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199925 has offset 1).

The definition of A199925 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199925.P17654054541753396030

`ogf((x^3+x^4+x^5+x^6)/(1-x-x^2-x^3+x^5))`
-/

namespace A199925.P17654054541753396030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 1, 1, 1] [1, -1, -1, -1, 0, 1] n

end

end A199925.P17654054541753396030

namespace A199925

/-- `ogf((x^3+x^4+x^5+x^6)/(1-x-x^2-x^3+x^5))` -/
def P17654054541753396030.Spec : Prop :=
  ∀ n, P17654054541753396030.a n = A199925 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17654054541753396030.correct : P17654054541753396030.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199925, Nat.add_sub_cancel, A199925.P17654054541753396030.a, A199925.P3948976962439719299.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199925

/-! ## A199925.P3948976962439719299

`a(n-1)+a(n-2)+a(n-3)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=2, a(5)=4, a(6)=8`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199925

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-5)` -/
def P3948976962439719299.Spec : Prop :=
  ∀ n, P3948976962439719299.a n = A199925 (n + 1)

theorem P3948976962439719299.correct : P3948976962439719299.Spec := by
  intro n
  simp only [A199925, Nat.add_sub_cancel]

end A199925

/-! ## A199925.P2395793079310950608

`∑[A199926(A178915(2+n))]`
-/

namespace A199925.P2395793079310950608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199926 (A178915 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199925.P2395793079310950608

namespace A199925

/-- `∑[A199926(A178915(2+n))]` -/
def P2395793079310950608.Spec : Prop :=
  ∀ n, P2395793079310950608.a n = A199925 (n + 1)

end A199925

/-! ## A199925.P17753284381569105345

`A199594(n+1)-A199926(n+1)`
-/

namespace A199925.P17753284381569105345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199594 (n + 1) - A199926 (n + 1)

end

end A199925.P17753284381569105345

namespace A199925

/-- `A199594(n+1)-A199926(n+1)` -/
def P17753284381569105345.Spec : Prop :=
  ∀ n, P17753284381569105345.a n = A199925 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17753284381569105345.correct : P17753284381569105345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199925] [A199925.P17753284381569105345.a, A199925.P3948976962439719299.a] [A199594, A199594.P1265403247992700483.a, A199926, A199926.P10577205192085687902.a]

end A199925

/-! ## A199925.P17351962702617746463

`∑[A199926(n+2)%A199926(n+4)]`
-/

namespace A199925.P17351962702617746463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199926 (n + 2)) (A199926 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199925.P17351962702617746463

namespace A199925

/-- `∑[A199926(n+2)%A199926(n+4)]` -/
def P17351962702617746463.Spec : Prop :=
  ∀ n, P17351962702617746463.a n = A199925 (n + 1)

end A199925

/-! ## A199925.P15073666592141719325

`A164388(n)-(A199926(n+1)+Δ[A164388(n)])`
-/

namespace A199925.P15073666592141719325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n - (A199926 (n + 1) + (f1 (n + 1) - f1 n))

end

end A199925.P15073666592141719325

namespace A199925

/-- `A164388(n)-(A199926(n+1)+Δ[A164388(n)])` -/
def P15073666592141719325.Spec : Prop :=
  ∀ n, P15073666592141719325.a n = A199925 (n + 1)

end A199925

/-! ## A199925.P14060674323725846154

`(A199594(n+1)+A164388(n))%(A199926(n+1)+A164388(n))`
-/

namespace A199925.P14060674323725846154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199594 (n + 1) + A164388 n) (A199926 (n + 1) + A164388 n)

end

end A199925.P14060674323725846154

namespace A199925

/-- `(A199594(n+1)+A164388(n))%(A199926(n+1)+A164388(n))` -/
def P14060674323725846154.Spec : Prop :=
  ∀ n, P14060674323725846154.a n = A199925 (n + 1)

end A199925

/-!
# A199926: Number of sequences of n coin flips that win on the last flip, if the sequence of flips ends with (1,1,1,1).

The programs for A199926, the canonical program `A199926.P10577205192085687902` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199926 has offset 1).

The definition of A199926 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199926.P16119611223818861889

`ogf((x^3-x^5-x^6)/(1-x-x^2-x^3+x^5))`
-/

namespace A199926.P16119611223818861889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 0, -1, -1] [1, -1, -1, -1, 0, 1] n

end

end A199926.P16119611223818861889

namespace A199926

/-- `ogf((x^3-x^5-x^6)/(1-x-x^2-x^3+x^5))` -/
def P16119611223818861889.Spec : Prop :=
  ∀ n, P16119611223818861889.a n = A199926 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16119611223818861889.correct : P16119611223818861889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199926, Nat.add_sub_cancel, A199926.P16119611223818861889.a, A199926.P10577205192085687902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199926

/-! ## A199926.P10577205192085687902

`a(n-1)+a(n-2)+a(n-3)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=1, a(6)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199926

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-5)` -/
def P10577205192085687902.Spec : Prop :=
  ∀ n, P10577205192085687902.a n = A199926 (n + 1)

theorem P10577205192085687902.correct : P10577205192085687902.Spec := by
  intro n
  simp only [A199926, Nat.add_sub_cancel]

end A199926

/-! ## A199926.P10307050144127520087

`A199594(n+1)-A199925(n+1)`
-/

namespace A199926.P10307050144127520087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199594 (n + 1) - A199925 (n + 1)

end

end A199926.P10307050144127520087

namespace A199926

/-- `A199594(n+1)-A199925(n+1)` -/
def P10307050144127520087.Spec : Prop :=
  ∀ n, P10307050144127520087.a n = A199926 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10307050144127520087.correct : P10307050144127520087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199926] [A199926.P10307050144127520087.a, A199926.P10577205192085687902.a] [A199594, A199594.P1265403247992700483.a, A199925, A199925.P3948976962439719299.a]

end A199926

/-! ## A199926.P13344714859322489337

`A199594(n+1)+A057428(n)*A199925(n+1)`
-/

namespace A199926.P13344714859322489337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199594 (n + 1) + A057428 n * A199925 (n + 1)

end

end A199926.P13344714859322489337

namespace A199926

/-- `A199594(n+1)+A057428(n)*A199925(n+1)` -/
def P13344714859322489337.Spec : Prop :=
  ∀ n, P13344714859322489337.a n = A199926 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13344714859322489337.correct : P13344714859322489337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199926] [A199926.P13344714859322489337.a, A199926.P10577205192085687902.a] [A057428, A057428.P8574537373872850588.a, A199594, A199594.P1265403247992700483.a, A199925, A199925.P3948976962439719299.a]

end A199926

/-! ## A199926.P3746689595977638930

`A164388(n)-(A199925(n+1)+Δ[A164388(n)])`
-/

namespace A199926.P3746689595977638930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n - (A199925 (n + 1) + (f1 (n + 1) - f1 n))

end

end A199926.P3746689595977638930

namespace A199926

/-- `A164388(n)-(A199925(n+1)+Δ[A164388(n)])` -/
def P3746689595977638930.Spec : Prop :=
  ∀ n, P3746689595977638930.a n = A199926 (n + 1)

end A199926

/-! ## A199926.P4992317376854186667

`A199925(n+4)-Δ[A199925(n+4)]-A199925(n+1)`
-/

namespace A199926.P4992317376854186667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199925 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199925 (n + 4) - (f1 (n + 1) - f1 n) - A199925 (n + 1)

end

end A199926.P4992317376854186667

namespace A199926

/-- `A199925(n+4)-Δ[A199925(n+4)]-A199925(n+1)` -/
def P4992317376854186667.Spec : Prop :=
  ∀ n, P4992317376854186667.a n = A199926 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4992317376854186667.correct : P4992317376854186667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199926] [A199926.P4992317376854186667.f1, A199926.P4992317376854186667.a, A199926.P10577205192085687902.a] [A199925, A199925.P3948976962439719299.a]

end A199926

/-! ## A199926.P12067830688592029430

`(A199594(n+1)+A164388(n))%(A199925(n+1)+A164388(n))`
-/

namespace A199926.P12067830688592029430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199594 (n + 1) + A164388 n) (A199925 (n + 1) + A164388 n)

end

end A199926.P12067830688592029430

namespace A199926

/-- `(A199594(n+1)+A164388(n))%(A199925(n+1)+A164388(n))` -/
def P12067830688592029430.Spec : Prop :=
  ∀ n, P12067830688592029430.a n = A199926 (n + 1)

end A199926

/-!
# A199927: Trisection 0 of A199802.

The programs for A199927, the canonical program `A199927.P8269495451805111397` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199927 has offset 0).

The definition of A199927 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199927.P8269495451805111397

`ogf((1+2x-x^2)/(1+x+5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199927

/-- `ogf((1+2x-x^2)/(1+x+5x^2-x^3+x^4))` -/
def P8269495451805111397.Spec : Prop :=
  ∀ n, P8269495451805111397.a n = A199927 n

theorem P8269495451805111397.correct : P8269495451805111397.Spec := by
  intro n
  simp only [A199927]

end A199927

/-! ## A199927.P9240853322408589499

`A199928(n)-A199930(n)`
-/

namespace A199927.P9240853322408589499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - A199930 n

end

end A199927.P9240853322408589499

namespace A199927

/-- `A199928(n)-A199930(n)` -/
def P9240853322408589499.Spec : Prop :=
  ∀ n, P9240853322408589499.a n = A199927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9240853322408589499.correct : P9240853322408589499.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199927, Nat.add_sub_cancel, A199927.P9240853322408589499.a, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, A199930, A199930.P14185802469318311638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199927

/-! ## A199927.P14002617784466342458

`A199928(n)-A199803(3*n)`
-/

namespace A199927.P14002617784466342458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - A199803 (3 * n)

end

end A199927.P14002617784466342458

namespace A199927

/-- `A199928(n)-A199803(3*n)` -/
def P14002617784466342458.Spec : Prop :=
  ∀ n, P14002617784466342458.a n = A199927 n

end A199927

/-! ## A199927.P13812750077016360841

`(-1)^n*A101496(A016789(n))`
-/

namespace A199927.P13812750077016360841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A101496 (A016789 n).toNat

end

end A199927.P13812750077016360841

namespace A199927

/-- `(-1)^n*A101496(A016789(n))` -/
def P13812750077016360841.Spec : Prop :=
  ∀ n, P13812750077016360841.a n = A199927 n

end A199927

/-! ## A199927.P8784533551929366846

`A199803(A016789(n))-A199930(n)`
-/

namespace A199927.P8784533551929366846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (A016789 n).toNat - A199930 n

end

end A199927.P8784533551929366846

namespace A199927

/-- `A199803(A016789(n))-A199930(n)` -/
def P8784533551929366846.Spec : Prop :=
  ∀ n, P8784533551929366846.a n = A199927 n

end A199927

/-! ## A199927.P12279494557103565933

`A199803(A016777(n)+1)-A199930(n)`
-/

namespace A199927.P12279494557103565933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (A016777 n + 1).toNat - A199930 n

end

end A199927.P12279494557103565933

namespace A199927

/-- `A199803(A016777(n)+1)-A199930(n)` -/
def P12279494557103565933.Spec : Prop :=
  ∀ n, P12279494557103565933.a n = A199927 n

end A199927

/-! ## A199927.P17628752962859362406

`A199928(n)-(A199931(n)+A199929(n))`
-/

namespace A199927.P17628752962859362406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - (A199931 n + A199929 n)

end

end A199927.P17628752962859362406

namespace A199927

/-- `A199928(n)-(A199931(n)+A199929(n))` -/
def P17628752962859362406.Spec : Prop :=
  ∀ n, P17628752962859362406.a n = A199927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17628752962859362406.correct : P17628752962859362406.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199927, Nat.add_sub_cancel, A199927.P17628752962859362406.a, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199927

/-! ## A199927.P871309862196221990

`A199933(n)-(A199931(n)+A199930(n))`
-/

namespace A199927.P871309862196221990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 n - (A199931 n + A199930 n)

end

end A199927.P871309862196221990

namespace A199927

/-- `A199933(n)-(A199931(n)+A199930(n))` -/
def P871309862196221990.Spec : Prop :=
  ∀ n, P871309862196221990.a n = A199927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P871309862196221990.correct : P871309862196221990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199927, Nat.add_sub_cancel, A199927.P871309862196221990.a, A199927.P8269495451805111397.a, A199930, A199930.P14185802469318311638.a, A199931, A199931.P2462697556145605078.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199927

/-! ## A199927.P9933103593818191556

`A199930(n+1)+A199931(n+1)-A199931(n)`
-/

namespace A199927.P9933103593818191556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 (n + 1) + (A199931 (n + 1) - A199931 n)

end

end A199927.P9933103593818191556

namespace A199927

/-- `A199930(n+1)+A199931(n+1)-A199931(n)` -/
def P9933103593818191556.Spec : Prop :=
  ∀ n, P9933103593818191556.a n = A199927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9933103593818191556.correct : P9933103593818191556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199927, Nat.add_sub_cancel, A199927.P9933103593818191556.a, A199927.P8269495451805111397.a, A199930, A199930.P14185802469318311638.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199927

/-! ## A199927.P8994751978152697383

`A199933(n+1)-(A199930(n+1)+A199929(n))`
-/

namespace A199927.P8994751978152697383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 (n + 1) - (A199930 (n + 1) + A199929 n)

end

end A199927.P8994751978152697383

namespace A199927

/-- `A199933(n+1)-(A199930(n+1)+A199929(n))` -/
def P8994751978152697383.Spec : Prop :=
  ∀ n, P8994751978152697383.a n = A199927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8994751978152697383.correct : P8994751978152697383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199927, Nat.add_sub_cancel, A199927.P8994751978152697383.a, A199927.P8269495451805111397.a, A199929, A199929.P13394476207808153898.a, A199930, A199930.P14185802469318311638.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199927

/-! ## A199927.P1459939953558520751

`A199802(3*n)`
-/

namespace A199927.P1459939953558520751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199802 (3 * n)

end

end A199927.P1459939953558520751

namespace A199927

/-- `A199802(3*n)` -/
def P1459939953558520751.Spec : Prop :=
  ∀ n, P1459939953558520751.a n = A199927 n

end A199927

/-! ## A199927.P14566234562508942604

`-A199744(A016789(n))`
-/

namespace A199927.P14566234562508942604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A199744 (A016789 n).toNat

end

end A199927.P14566234562508942604

namespace A199927

/-- `-A199744(A016789(n))` -/
def P14566234562508942604.Spec : Prop :=
  ∀ n, P14566234562508942604.a n = A199927 n

end A199927

/-! ## A199927.P13397213267081910059

`A199928(n+1)-(A199929(n+1)+A199929(n))`
-/

namespace A199927.P13397213267081910059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 (n + 1) - (A199929 (n + 1) + A199929 n)

end

end A199927.P13397213267081910059

namespace A199927

/-- `A199928(n+1)-(A199929(n+1)+A199929(n))` -/
def P13397213267081910059.Spec : Prop :=
  ∀ n, P13397213267081910059.a n = A199927 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13397213267081910059.correct : P13397213267081910059.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199927, Nat.add_sub_cancel, A199927.P13397213267081910059.a, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199927

/-!
# A199928: Trisection 1 of A199802.

The programs for A199928, the canonical program `A199928.P13045818821634230545` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199928 has offset 0).

The definition of A199928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199928.P13045818821634230545

`ogf((2+x+x^2)/(1+x+5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199928

/-- `ogf((2+x+x^2)/(1+x+5x^2-x^3+x^4))` -/
def P13045818821634230545.Spec : Prop :=
  ∀ n, P13045818821634230545.a n = A199928 n

theorem P13045818821634230545.correct : P13045818821634230545.Spec := by
  intro n
  simp only [A199928]

end A199928

/-! ## A199928.P17595859429423267305

`A199803(3*n+2)`
-/

namespace A199928.P17595859429423267305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (3 * n + 2)

end

end A199928.P17595859429423267305

namespace A199928

/-- `A199803(3*n+2)` -/
def P17595859429423267305.Spec : Prop :=
  ∀ n, P17595859429423267305.a n = A199928 n

end A199928

/-! ## A199928.P754872139437659519

`A199930(n)+A199927(n)`
-/

namespace A199928.P754872139437659519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 n + A199927 n

end

end A199928.P754872139437659519

namespace A199928

/-- `A199930(n)+A199927(n)` -/
def P754872139437659519.Spec : Prop :=
  ∀ n, P754872139437659519.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P754872139437659519.correct : P754872139437659519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P754872139437659519.a, A199928.P13045818821634230545.a, A199927, A199927.P8269495451805111397.a, A199930, A199930.P14185802469318311638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P9148728917080774380

`A199933(n)-A199931(n)`
-/

namespace A199928.P9148728917080774380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 n - A199931 n

end

end A199928.P9148728917080774380

namespace A199928

/-- `A199933(n)-A199931(n)` -/
def P9148728917080774380.Spec : Prop :=
  ∀ n, P9148728917080774380.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9148728917080774380.correct : P9148728917080774380.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P9148728917080774380.a, A199928.P13045818821634230545.a, A199931, A199931.P2462697556145605078.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P13455823278524130021

`A199930(n+1)-A199933(n+2)`
-/

namespace A199928.P13455823278524130021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 (n + 1) - A199933 (n + 2)

end

end A199928.P13455823278524130021

namespace A199928

/-- `A199930(n+1)-A199933(n+2)` -/
def P13455823278524130021.Spec : Prop :=
  ∀ n, P13455823278524130021.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13455823278524130021.correct : P13455823278524130021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P13455823278524130021.a, A199928.P13045818821634230545.a, A199930, A199930.P14185802469318311638.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P4745928676910473803

`(A199933(n)-Δ[A199933(n+1)])/3`
-/

namespace A199928.P4745928676910473803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199933 n - (f1 (n + 1) - f1 n) : ℚ) / 3

end

end A199928.P4745928676910473803

namespace A199928

/-- `(A199933(n)-Δ[A199933(n+1)])/3` -/
def P4745928676910473803.Spec : Prop :=
  ∀ n, P4745928676910473803.a n = (A199928 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4745928676910473803.correct : P4745928676910473803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P4745928676910473803.f1, A199928.P4745928676910473803.a, A199928.P13045818821634230545.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P616506817338863655

`A199927(n)+A199931(n)+A199929(n)`
-/

namespace A199928.P616506817338863655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199927 n + (A199931 n + A199929 n)

end

end A199928.P616506817338863655

namespace A199928

/-- `A199927(n)+A199931(n)+A199929(n)` -/
def P616506817338863655.Spec : Prop :=
  ∀ n, P616506817338863655.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P616506817338863655.correct : P616506817338863655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P616506817338863655.a, A199928.P13045818821634230545.a, A199927, A199927.P8269495451805111397.a, A199929, A199929.P13394476207808153898.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P11457855278546072079

`A199929(n)+A199933(n)-A199930(n)`
-/

namespace A199928.P11457855278546072079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199929 n + (A199933 n - A199930 n)

end

end A199928.P11457855278546072079

namespace A199928

/-- `A199929(n)+A199933(n)-A199930(n)` -/
def P11457855278546072079.Spec : Prop :=
  ∀ n, P11457855278546072079.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11457855278546072079.correct : P11457855278546072079.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P11457855278546072079.a, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, A199930, A199930.P14185802469318311638.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P9292473084148332491

`A199931(n+1)+A199930(n+1)+A199929(n)`
-/

namespace A199928.P9292473084148332491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199931 (n + 1) + (A199930 (n + 1) + A199929 n)

end

end A199928.P9292473084148332491

namespace A199928

/-- `A199931(n+1)+A199930(n+1)+A199929(n)` -/
def P9292473084148332491.Spec : Prop :=
  ∀ n, P9292473084148332491.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9292473084148332491.correct : P9292473084148332491.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P9292473084148332491.a, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, A199930, A199930.P14185802469318311638.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-! ## A199928.P18342525212227142956

`A199802(3*n+1)`
-/

namespace A199928.P18342525212227142956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199802 (3 * n + 1)

end

end A199928.P18342525212227142956

namespace A199928

/-- `A199802(3*n+1)` -/
def P18342525212227142956.Spec : Prop :=
  ∀ n, P18342525212227142956.a n = A199928 n

end A199928

/-! ## A199928.P13227423173731050765

`A199927(n+1)+A199931(n+1)+A199931(n)`
-/

namespace A199928.P13227423173731050765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199927 (n + 1) + (A199931 (n + 1) + A199931 n)

end

end A199928.P13227423173731050765

namespace A199928

/-- `A199927(n+1)+A199931(n+1)+A199931(n)` -/
def P13227423173731050765.Spec : Prop :=
  ∀ n, P13227423173731050765.a n = A199928 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13227423173731050765.correct : P13227423173731050765.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199928, Nat.add_sub_cancel, A199928.P13227423173731050765.a, A199928.P13045818821634230545.a, A199927, A199927.P8269495451805111397.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199928

/-!
# A199929: Trisection 2 of A199802.

The programs for A199929, the canonical program `A199929.P13394476207808153898` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199929 has offset 0).

The definition of A199929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199929.P13394476207808153898

`ogf((2-2x+x^2)/(1+x+5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199929

/-- `ogf((2-2x+x^2)/(1+x+5x^2-x^3+x^4))` -/
def P13394476207808153898.Spec : Prop :=
  ∀ n, P13394476207808153898.a n = A199929 n

theorem P13394476207808153898.correct : P13394476207808153898.Spec := by
  intro n
  simp only [A199929]

end A199929

/-! ## A199929.P131993033775774633

`A199930(n)-A199931(n)`
-/

namespace A199929.P131993033775774633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 n - A199931 n

end

end A199929.P131993033775774633

namespace A199929

/-- `A199930(n)-A199931(n)` -/
def P131993033775774633.Spec : Prop :=
  ∀ n, P131993033775774633.a n = A199929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P131993033775774633.correct : P131993033775774633.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199929, Nat.add_sub_cancel, A199929.P131993033775774633.a, A199929.P13394476207808153898.a, A199930, A199930.P14185802469318311638.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199929

/-! ## A199929.P7288130491351412112

`A199803(3*n)-A199931(n)`
-/

namespace A199929.P7288130491351412112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (3 * n) - A199931 n

end

end A199929.P7288130491351412112

namespace A199929

/-- `A199803(3*n)-A199931(n)` -/
def P7288130491351412112.Spec : Prop :=
  ∀ n, P7288130491351412112.a n = A199929 n

end A199929

/-! ## A199929.P2919813017044911463

`A199803(3*n)-A199803(3*n+1)`
-/

namespace A199929.P2919813017044911463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (3 * n) - A199803 (3 * n + 1)

end

end A199929.P2919813017044911463

namespace A199929

/-- `A199803(3*n)-A199803(3*n+1)` -/
def P2919813017044911463.Spec : Prop :=
  ∀ n, P2919813017044911463.a n = A199929 n

end A199929

/-! ## A199929.P6029446416610656183

`A199930(n)-A199803(A016777(n))`
-/

namespace A199929.P6029446416610656183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 n - A199803 (A016777 n).toNat

end

end A199929.P6029446416610656183

namespace A199929

/-- `A199930(n)-A199803(A016777(n))` -/
def P6029446416610656183.Spec : Prop :=
  ∀ n, P6029446416610656183.a n = A199929 n

end A199929

/-! ## A199929.P15068765959811375046

`A199930(n)-A199803(A016789(n)-1)`
-/

namespace A199929.P15068765959811375046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 n - A199803 (A016789 n - 1).toNat

end

end A199929.P15068765959811375046

namespace A199929

/-- `A199930(n)-A199803(A016789(n)-1)` -/
def P15068765959811375046.Spec : Prop :=
  ∀ n, P15068765959811375046.a n = A199929 n

end A199929

/-! ## A199929.P7030535682661025826

`A199928(n)-(A199931(n)+A199927(n))`
-/

namespace A199929.P7030535682661025826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - (A199931 n + A199927 n)

end

end A199929.P7030535682661025826

namespace A199929

/-- `A199928(n)-(A199931(n)+A199927(n))` -/
def P7030535682661025826.Spec : Prop :=
  ∀ n, P7030535682661025826.a n = A199929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7030535682661025826.correct : P7030535682661025826.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199929, Nat.add_sub_cancel, A199929.P7030535682661025826.a, A199929.P13394476207808153898.a, A199927, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199929

/-! ## A199929.P3344156419810103382

`A199928(n)+A199930(n)-A199933(n)`
-/

namespace A199929.P3344156419810103382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n + (A199930 n - A199933 n)

end

end A199929.P3344156419810103382

namespace A199929

/-- `A199928(n)+A199930(n)-A199933(n)` -/
def P3344156419810103382.Spec : Prop :=
  ∀ n, P3344156419810103382.a n = A199929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3344156419810103382.correct : P3344156419810103382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199929, Nat.add_sub_cancel, A199929.P3344156419810103382.a, A199929.P13394476207808153898.a, A199928, A199928.P13045818821634230545.a, A199930, A199930.P14185802469318311638.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199929

/-! ## A199929.P14071152359153272144

`A199933(n+1)-(A199930(n+1)+A199927(n))`
-/

namespace A199929.P14071152359153272144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 (n + 1) - (A199930 (n + 1) + A199927 n)

end

end A199929.P14071152359153272144

namespace A199929

/-- `A199933(n+1)-(A199930(n+1)+A199927(n))` -/
def P14071152359153272144.Spec : Prop :=
  ∀ n, P14071152359153272144.a n = A199929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14071152359153272144.correct : P14071152359153272144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199929, Nat.add_sub_cancel, A199929.P14071152359153272144.a, A199929.P13394476207808153898.a, A199927, A199927.P8269495451805111397.a, A199930, A199930.P14185802469318311638.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199929

/-! ## A199929.P16221340837502244326

`A199927(n+1)+A199931(n+1)-A199927(n)`
-/

namespace A199929.P16221340837502244326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199927 (n + 1) + (A199931 (n + 1) - A199927 n)

end

end A199929.P16221340837502244326

namespace A199929

/-- `A199927(n+1)+A199931(n+1)-A199927(n)` -/
def P16221340837502244326.Spec : Prop :=
  ∀ n, P16221340837502244326.a n = A199929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16221340837502244326.correct : P16221340837502244326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199929, Nat.add_sub_cancel, A199929.P16221340837502244326.a, A199929.P13394476207808153898.a, A199927, A199927.P8269495451805111397.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199929

/-! ## A199929.P6326020939919181904

`A199927(n+1)+A199928(n)-A199933(n+1)`
-/

namespace A199929.P6326020939919181904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199927 (n + 1) + (A199928 n - A199933 (n + 1))

end

end A199929.P6326020939919181904

namespace A199929

/-- `A199927(n+1)+A199928(n)-A199933(n+1)` -/
def P6326020939919181904.Spec : Prop :=
  ∀ n, P6326020939919181904.a n = A199929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6326020939919181904.correct : P6326020939919181904.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199929, Nat.add_sub_cancel, A199929.P6326020939919181904.a, A199929.P13394476207808153898.a, A199927, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199929

/-! ## A199929.P9999557781889310965

`A199802(3*n+2)`
-/

namespace A199929.P9999557781889310965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199802 (3 * n + 2)

end

end A199929.P9999557781889310965

namespace A199929

/-- `A199802(3*n+2)` -/
def P9999557781889310965.Spec : Prop :=
  ∀ n, P9999557781889310965.a n = A199929 n

end A199929

/-!
# A199930: Trisection 0 of A199803.

The programs for A199930, the canonical program `A199930.P14185802469318311638` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199930 has offset 0).

The definition of A199930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199930.P14185802469318311638

`ogf((1-x+2x^2)/(1+x+5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199930

/-- `ogf((1-x+2x^2)/(1+x+5x^2-x^3+x^4))` -/
def P14185802469318311638.Spec : Prop :=
  ∀ n, P14185802469318311638.a n = A199930 n

theorem P14185802469318311638.correct : P14185802469318311638.Spec := by
  intro n
  simp only [A199930]

end A199930

/-! ## A199930.P7858068792414983377

`A199803(3*n)`
-/

namespace A199930.P7858068792414983377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (3 * n)

end

end A199930.P7858068792414983377

namespace A199930

/-- `A199803(3*n)` -/
def P7858068792414983377.Spec : Prop :=
  ∀ n, P7858068792414983377.a n = A199930 n

end A199930

/-! ## A199930.P8230072714203864422

`round(A199803(A008486(n))+2/A008706(n))`
-/

namespace A199930.P8230072714203864422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A199803 (A008486 n).toNat : ℚ) + 2 / (A008706 n : ℚ))

end

end A199930.P8230072714203864422

namespace A199930

/-- `round(A199803(A008486(n))+2/A008706(n))` -/
def P8230072714203864422.Spec : Prop :=
  ∀ n, P8230072714203864422.a n = A199930 n

end A199930

/-! ## A199930.P3178106994678695102

`round(A199803(A008486(n))+2/A010005(n))`
-/

namespace A199930.P3178106994678695102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A199803 (A008486 n).toNat : ℚ) + 2 / (A010005 n : ℚ))

end

end A199930.P3178106994678695102

namespace A199930

/-- `round(A199803(A008486(n))+2/A010005(n))` -/
def P3178106994678695102.Spec : Prop :=
  ∀ n, P3178106994678695102.a n = A199930 n

end A199930

/-! ## A199930.P15643030757713124771

`A199931(n)+A199929(n)`
-/

namespace A199930.P15643030757713124771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199931 n + A199929 n

end

end A199930.P15643030757713124771

namespace A199930

/-- `A199931(n)+A199929(n)` -/
def P15643030757713124771.Spec : Prop :=
  ∀ n, P15643030757713124771.a n = A199930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15643030757713124771.correct : P15643030757713124771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199930, Nat.add_sub_cancel, A199930.P15643030757713124771.a, A199930.P14185802469318311638.a, A199929, A199929.P13394476207808153898.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199930

/-! ## A199930.P2011892327118346835

`A199928(n)-A199927(n)`
-/

namespace A199930.P2011892327118346835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - A199927 n

end

end A199930.P2011892327118346835

namespace A199930

/-- `A199928(n)-A199927(n)` -/
def P2011892327118346835.Spec : Prop :=
  ∀ n, P2011892327118346835.a n = A199930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2011892327118346835.correct : P2011892327118346835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199930, Nat.add_sub_cancel, A199930.P2011892327118346835.a, A199930.P14185802469318311638.a, A199927, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199930

/-! ## A199930.P2834332210265200343

`A199929(n)+A199933(n)-A199928(n)`
-/

namespace A199930.P2834332210265200343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199929 n + (A199933 n - A199928 n)

end

end A199930.P2834332210265200343

namespace A199930

/-- `A199929(n)+A199933(n)-A199928(n)` -/
def P2834332210265200343.Spec : Prop :=
  ∀ n, P2834332210265200343.a n = A199930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2834332210265200343.correct : P2834332210265200343.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199930, Nat.add_sub_cancel, A199930.P2834332210265200343.a, A199930.P14185802469318311638.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199930

/-! ## A199930.P5510995422333658140

`A199933(n)-(A199931(n)+A199927(n))`
-/

namespace A199930.P5510995422333658140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 n - (A199931 n + A199927 n)

end

end A199930.P5510995422333658140

namespace A199930

/-- `A199933(n)-(A199931(n)+A199927(n))` -/
def P5510995422333658140.Spec : Prop :=
  ∀ n, P5510995422333658140.a n = A199930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5510995422333658140.correct : P5510995422333658140.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199930, Nat.add_sub_cancel, A199930.P5510995422333658140.a, A199930.P14185802469318311638.a, A199927, A199927.P8269495451805111397.a, A199931, A199931.P2462697556145605078.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199930

/-! ## A199930.P11917000055306697870

`-A199744(3*n+1)`
-/

namespace A199930.P11917000055306697870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A199744 (3 * n + 1)

end

end A199930.P11917000055306697870

namespace A199930

/-- `-A199744(3*n+1)` -/
def P11917000055306697870.Spec : Prop :=
  ∀ n, P11917000055306697870.a n = A199930 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11917000055306697870.correct : P11917000055306697870.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199930] [A199930.P11917000055306697870.a, A199930.P14185802469318311638.a] [A199744, A199744.P15440960796344854694.a]

end A199930

/-! ## A199930.P9140249429086275534

`A199928(n)-A199802(3*n)`
-/

namespace A199930.P9140249429086275534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - A199802 (3 * n)

end

end A199930.P9140249429086275534

namespace A199930

/-- `A199928(n)-A199802(3*n)` -/
def P9140249429086275534.Spec : Prop :=
  ∀ n, P9140249429086275534.a n = A199930 n

end A199930

/-! ## A199930.P10958323486096350144

`A199927(n+1)+A199933(n)-A199933(n+1)`
-/

namespace A199930.P10958323486096350144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199927 (n + 1) + (A199933 n - A199933 (n + 1))

end

end A199930.P10958323486096350144

namespace A199930

/-- `A199927(n+1)+A199933(n)-A199933(n+1)` -/
def P10958323486096350144.Spec : Prop :=
  ∀ n, P10958323486096350144.a n = A199930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10958323486096350144.correct : P10958323486096350144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199930, Nat.add_sub_cancel, A199930.P10958323486096350144.a, A199930.P14185802469318311638.a, A199927, A199927.P8269495451805111397.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199930

/-!
# A199931: Trisection 1 of A199803.

The programs for A199931, the canonical program `A199931.P2462697556145605078` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199931 has offset 0).

The definition of A199931 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199931.P2462697556145605078

`ogf((-1+x+x^2)/(1+x+5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199931

/-- `ogf((-1+x+x^2)/(1+x+5x^2-x^3+x^4))` -/
def P2462697556145605078.Spec : Prop :=
  ∀ n, P2462697556145605078.a n = A199931 n

theorem P2462697556145605078.correct : P2462697556145605078.Spec := by
  intro n
  simp only [A199931]

end A199931

/-! ## A199931.P16336687389798306724

`A199803(3*n+1)`
-/

namespace A199931.P16336687389798306724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (3 * n + 1)

end

end A199931.P16336687389798306724

namespace A199931

/-- `A199803(3*n+1)` -/
def P16336687389798306724.Spec : Prop :=
  ∀ n, P16336687389798306724.a n = A199931 n

end A199931

/-! ## A199931.P8756067434962523738

`A199930(n)-A199929(n)`
-/

namespace A199931.P8756067434962523738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 n - A199929 n

end

end A199931.P8756067434962523738

namespace A199931

/-- `A199930(n)-A199929(n)` -/
def P8756067434962523738.Spec : Prop :=
  ∀ n, P8756067434962523738.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8756067434962523738.correct : P8756067434962523738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P8756067434962523738.a, A199931.P2462697556145605078.a, A199929, A199929.P13394476207808153898.a, A199930, A199930.P14185802469318311638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-! ## A199931.P18392914885744695933

`A199933(n)-A199928(n)`
-/

namespace A199931.P18392914885744695933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 n - A199928 n

end

end A199931.P18392914885744695933

namespace A199931

/-- `A199933(n)-A199928(n)` -/
def P18392914885744695933.Spec : Prop :=
  ∀ n, P18392914885744695933.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18392914885744695933.correct : P18392914885744695933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P18392914885744695933.a, A199931.P2462697556145605078.a, A199928, A199928.P13045818821634230545.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-! ## A199931.P12331787085699641369

`A199928(n)-(A199929(n)+A199927(n))`
-/

namespace A199931.P12331787085699641369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n - (A199929 n + A199927 n)

end

end A199931.P12331787085699641369

namespace A199931

/-- `A199928(n)-(A199929(n)+A199927(n))` -/
def P12331787085699641369.Spec : Prop :=
  ∀ n, P12331787085699641369.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12331787085699641369.correct : P12331787085699641369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P12331787085699641369.a, A199931.P2462697556145605078.a, A199927, A199927.P8269495451805111397.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-! ## A199931.P5147635318876623800

`A199933(n)-(A199930(n)+A199927(n))`
-/

namespace A199931.P5147635318876623800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 n - (A199930 n + A199927 n)

end

end A199931.P5147635318876623800

namespace A199931

/-- `A199933(n)-(A199930(n)+A199927(n))` -/
def P5147635318876623800.Spec : Prop :=
  ∀ n, P5147635318876623800.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5147635318876623800.correct : P5147635318876623800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P5147635318876623800.a, A199931.P2462697556145605078.a, A199927, A199927.P8269495451805111397.a, A199930, A199930.P14185802469318311638.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-! ## A199931.P13448748612883337435

`Δ[∑[A199929(n)]-A199928(n)]`
-/

namespace A199931.P13448748612883337435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199929 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A199928 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199931.P13448748612883337435

namespace A199931

/-- `Δ[∑[A199929(n)]-A199928(n)]` -/
def P13448748612883337435.Spec : Prop :=
  ∀ n, P13448748612883337435.a n = A199931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13448748612883337435.correct : P13448748612883337435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199931] [A199931.P13448748612883337435.f2, A199931.P13448748612883337435.f1, A199931.P13448748612883337435.a, A199931.P2462697556145605078.a] [A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a]

end A199931

/-! ## A199931.P15708560573408587539

`A199929(n+1)-Δ[A199928(n)]`
-/

namespace A199931.P15708560573408587539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199929 (n + 1) - (f1 (n + 1) - f1 n)

end

end A199931.P15708560573408587539

namespace A199931

/-- `A199929(n+1)-Δ[A199928(n)]` -/
def P15708560573408587539.Spec : Prop :=
  ∀ n, P15708560573408587539.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15708560573408587539.correct : P15708560573408587539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P15708560573408587539.f1, A199931.P15708560573408587539.a, A199931.P2462697556145605078.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-! ## A199931.P10587452302140981474

`A199929(n+1)+A199928(n)-A199928(n+1)`
-/

namespace A199931.P10587452302140981474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199929 (n + 1) + (A199928 n - A199928 (n + 1))

end

end A199931.P10587452302140981474

namespace A199931

/-- `A199929(n+1)+A199928(n)-A199928(n+1)` -/
def P10587452302140981474.Spec : Prop :=
  ∀ n, P10587452302140981474.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10587452302140981474.correct : P10587452302140981474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P10587452302140981474.a, A199931.P2462697556145605078.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-! ## A199931.P10615610722987792622

`A199933(n+1)-(A199927(n+1)+A199927(n))`
-/

namespace A199931.P10615610722987792622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199933 (n + 1) - (A199927 (n + 1) + A199927 n)

end

end A199931.P10615610722987792622

namespace A199931

/-- `A199933(n+1)-(A199927(n+1)+A199927(n))` -/
def P10615610722987792622.Spec : Prop :=
  ∀ n, P10615610722987792622.a n = A199931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10615610722987792622.correct : P10615610722987792622.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199931, Nat.add_sub_cancel, A199931.P10615610722987792622.a, A199931.P2462697556145605078.a, A199927, A199927.P8269495451805111397.a, A199933, A199933.P11030996445987214888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199931

/-!
# A199932: Number of meanders of length n.

The programs for A199932, there is no canonical definition to state claims against.
-/

/-! ## A199932.P2795836807354730433

`A200062(n+1)+2^n`
-/

namespace A199932.P2795836807354730433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200062 (n + 1) + (2 ^ n : ℤ)

end

end A199932.P2795836807354730433

/-! ## A199932.P13048226054423838313

`or(A000079(n), A200062(n+1))`
-/

namespace A199932.P13048226054423838313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000079 n) (A200062 (n + 1))

end

end A199932.P13048226054423838313

/-! ## A199932.P14370374747418937801

`or(∑[A011782(n)], A200062(n+1))`
-/

namespace A199932.P14370374747418937801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f1 j) (A200062 (n + 1))

end

end A199932.P14370374747418937801

/-! ## A199932.P10987059841340499411

`or(Δ[A000051(n)], A200062(n+1))`
-/

namespace A199932.P10987059841340499411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A200062 (n + 1))

end

end A199932.P10987059841340499411

/-! ## A199932.P9105883388426713531

`or(Δ[A000225(n)], A200062(n+1))`
-/

namespace A199932.P9105883388426713531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A200062 (n + 1))

end

end A199932.P9105883388426713531

/-!
# A199933: Trisection 0 of A199744.

The programs for A199933, the canonical program `A199933.P11030996445987214888` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199933 has offset 0).

The definition of A199933 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199933.P11030996445987214888

`ogf((1+2x+2x^2)/(1+x+5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199933

/-- `ogf((1+2x+2x^2)/(1+x+5x^2-x^3+x^4))` -/
def P11030996445987214888.Spec : Prop :=
  ∀ n, P11030996445987214888.a n = A199933 n

theorem P11030996445987214888.correct : P11030996445987214888.Spec := by
  intro n
  simp only [A199933]

end A199933

/-! ## A199933.P14759041773295632807

`A199744(3*n)`
-/

namespace A199933.P14759041773295632807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199744 (3 * n)

end

end A199933.P14759041773295632807

namespace A199933

/-- `A199744(3*n)` -/
def P14759041773295632807.Spec : Prop :=
  ∀ n, P14759041773295632807.a n = A199933 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14759041773295632807.correct : P14759041773295632807.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199933] [A199933.P14759041773295632807.a, A199933.P11030996445987214888.a] [A199744, A199744.P15440960796344854694.a]

end A199933

/-! ## A199933.P14713667990986939941

`A199931(n)+A199928(n)`
-/

namespace A199933.P14713667990986939941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199931 n + A199928 n

end

end A199933.P14713667990986939941

namespace A199933

/-- `A199931(n)+A199928(n)` -/
def P14713667990986939941.Spec : Prop :=
  ∀ n, P14713667990986939941.a n = A199933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14713667990986939941.correct : P14713667990986939941.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199933, Nat.add_sub_cancel, A199933.P14713667990986939941.a, A199933.P11030996445987214888.a, A199928, A199928.P13045818821634230545.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199933

/-! ## A199933.P17114715360517070785

`A199803(3*n+1)+A199803(3*n+2)`
-/

namespace A199933.P17114715360517070785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199803 (3 * n + 1) + A199803 (3 * n + 2)

end

end A199933.P17114715360517070785

namespace A199933

/-- `A199803(3*n+1)+A199803(3*n+2)` -/
def P17114715360517070785.Spec : Prop :=
  ∀ n, P17114715360517070785.a n = A199933 n

end A199933

/-! ## A199933.P15069126868900556881

`A199928(n)+A199803(A016777(n))`
-/

namespace A199933.P15069126868900556881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n + A199803 (A016777 n).toNat

end

end A199933.P15069126868900556881

namespace A199933

/-- `A199928(n)+A199803(A016777(n))` -/
def P15069126868900556881.Spec : Prop :=
  ∀ n, P15069126868900556881.a n = A199933 n

end A199933

/-! ## A199933.P10181507204394741714

`A199927(n)+A199931(n)+A199930(n)`
-/

namespace A199933.P10181507204394741714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199927 n + (A199931 n + A199930 n)

end

end A199933.P10181507204394741714

namespace A199933

/-- `A199927(n)+A199931(n)+A199930(n)` -/
def P10181507204394741714.Spec : Prop :=
  ∀ n, P10181507204394741714.a n = A199933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10181507204394741714.correct : P10181507204394741714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199933, Nat.add_sub_cancel, A199933.P10181507204394741714.a, A199933.P11030996445987214888.a, A199927, A199927.P8269495451805111397.a, A199930, A199930.P14185802469318311638.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, -1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199933

/-! ## A199933.P13652875010741876248

`A199928(n)+A199930(n)-A199929(n)`
-/

namespace A199933.P13652875010741876248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199928 n + (A199930 n - A199929 n)

end

end A199933.P13652875010741876248

namespace A199933

/-- `A199928(n)+A199930(n)-A199929(n)` -/
def P13652875010741876248.Spec : Prop :=
  ∀ n, P13652875010741876248.a n = A199933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13652875010741876248.correct : P13652875010741876248.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199933, Nat.add_sub_cancel, A199933.P13652875010741876248.a, A199933.P11030996445987214888.a, A199928, A199928.P13045818821634230545.a, A199929, A199929.P13394476207808153898.a, A199930, A199930.P14185802469318311638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199933

/-! ## A199933.P6374145427248728618

`A199930(n+1)+A199931(n+1)+A199930(n)`
-/

namespace A199933.P6374145427248728618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199930 (n + 1) + (A199931 (n + 1) + A199930 n)

end

end A199933.P6374145427248728618

namespace A199933

/-- `A199930(n+1)+A199931(n+1)+A199930(n)` -/
def P6374145427248728618.Spec : Prop :=
  ∀ n, P6374145427248728618.a n = A199933 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6374145427248728618.correct : P6374145427248728618.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199933, Nat.add_sub_cancel, A199933.P6374145427248728618.a, A199933.P11030996445987214888.a, A199930, A199930.P14185802469318311638.a, A199931, A199931.P2462697556145605078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-1, 1, 1] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 2] [1, 1, 5, -1, 1] [1] [1, 1, 5, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A199933

/-!
# A199934: Extended d-block elements for Janet table.

The programs for A199934, there is no canonical definition to state claims against.
-/

/-! ## A199934.P5858660463417652414

`∑[gcd(A057460(n+5), A057464(n+1))]`
-/

namespace A199934.P5858660463417652414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A057460 (n + 5)) (A057464 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199934.P5858660463417652414

/-! ## A199934.P6272959339224785891

`∑[gcd(A074000(n+5), A292943(2*n+1))]`
-/

namespace A199934.P6272959339224785891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A074000 (n + 5)) (A292943 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199934.P6272959339224785891

/-! ## A199934.P883813004188776908

`∑[gcd(comp[2*n+3], A109839(2*n+5))]`
-/

namespace A199934.P883813004188776908
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) (A109839 (2 * n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199934.P883813004188776908

/-! ## A199934.P8937083422164849996

`∑[gcd(A109839(2*n+5), A124395(n+2))]`
-/

namespace A199934.P8937083422164849996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A109839 (2 * n + 5)) (A124395 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199934.P8937083422164849996

/-! ## A199934.P13564250100285526633

`A274340(A243891(n+1))+A247758(n+3)`
-/

namespace A199934.P13564250100285526633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274340 (A243891 (n + 1)).toNat + A247758 (n + 3)

end

end A199934.P13564250100285526633

/-!
# A199935: Size (b^3_n) of unit sphere in a certain graph (see Hazama article for precise definition).

The programs for A199935, the canonical program `A199935.P9469126348743973828` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199935 has offset 2).

The definition of A199935 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A199935.P13802636135099907659

`ogf((2x^2-x^3)/(1-3x+3x^2-x^3-x^4+x^5))`
-/

namespace A199935.P13802636135099907659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, -1] [1, -3, 3, -1, -1, 1] n

end

end A199935.P13802636135099907659

namespace A199935

/-- `ogf((2x^2-x^3)/(1-3x+3x^2-x^3-x^4+x^5))` -/
def P13802636135099907659.Spec : Prop :=
  ∀ n, P13802636135099907659.a n = A199935 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P13802636135099907659.correct : P13802636135099907659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199935, Nat.add_sub_cancel, A199935.P13802636135099907659.a, A199935.P9469126348743973828.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A199935

/-! ## A199935.P9469126348743973828

`3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=5, a(4)=9`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199935

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)-a(n-5)` -/
def P9469126348743973828.Spec : Prop :=
  ∀ n, P9469126348743973828.a n = A199935 (n + 2)

theorem P9469126348743973828.correct : P9469126348743973828.Spec := by
  intro n
  simp only [A199935, Nat.add_sub_cancel]

end A199935

/-! ## A199935.P17304923160854254746

`∑[2*a(n-1)-a(n-2)+a(n-4)]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3, a(4)=4`
-/

namespace A199935.P17304923160854254746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 3, 4] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 2) + f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199935.P17304923160854254746

namespace A199935

/-- `∑[2*a(n-1)-a(n-2)+a(n-4)]` -/
def P17304923160854254746.Spec : Prop :=
  ∀ n, P17304923160854254746.a n = A199935 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P17304923160854254746.correct : P17304923160854254746.Spec := by
  sequence_tactic Tactics.keepers_merged [A199935] [A199935.P17304923160854254746.f1, A199935.P17304923160854254746.a, A199935.P9469126348743973828.a] []

end A199935

/-! ## A199935.P16650907654089341060

`abs(A111734(2+n))-1`
-/

namespace A199935.P16650907654089341060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A111734 (2 + n)| - 1

end

end A199935.P16650907654089341060

namespace A199935

/-- `abs(A111734(2+n))-1` -/
def P16650907654089341060.Spec : Prop :=
  ∀ n, P16650907654089341060.a n = A199935 (n + 2)

end A199935

/-! ## A199935.P8870454383643348129

`∑[Δ[A000032(n)]-a(n-3)]` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A199935.P8870454383643348129
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  f2 (n + 1) - f2 n - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199935.P8870454383643348129

namespace A199935

/-- `∑[Δ[A000032(n)]-a(n-3)]` -/
def P8870454383643348129.Spec : Prop :=
  ∀ n, P8870454383643348129.a n = A199935 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8870454383643348129.correct : P8870454383643348129.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199935] [A199935.P8870454383643348129.f2, A199935.P8870454383643348129.f1, A199935.P8870454383643348129.a, A199935.P9469126348743973828.a] [A000032, A000032.P8352177345629330861.a]

end A199935

/-! ## A199935.P11876865708777512561

`∑[A000032(n-1)-a(n-3)]` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A199935.P11876865708777512561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  A000032 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199935.P11876865708777512561

namespace A199935

/-- `∑[A000032(n-1)-a(n-3)]` -/
def P11876865708777512561.Spec : Prop :=
  ∀ n, P11876865708777512561.a n = A199935 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11876865708777512561.correct : P11876865708777512561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199935] [A199935.P11876865708777512561.f1, A199935.P11876865708777512561.a, A199935.P9469126348743973828.a] [A000032, A000032.P8352177345629330861.a]

end A199935

/-! ## A199935.P13991701237990387345

`A000032(n+1)-(a(n-3)+2)` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A199935.P13991701237990387345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  A000032 (n + 1) - (a (n - 3) + 2)

end

end A199935.P13991701237990387345

namespace A199935

/-- `A000032(n+1)-(a(n-3)+2)` -/
def P13991701237990387345.Spec : Prop :=
  ∀ n, P13991701237990387345.a n = A199935 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13991701237990387345.correct : P13991701237990387345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199935] [A199935.P13991701237990387345.a, A199935.P9469126348743973828.a] [A000032, A000032.P8352177345629330861.a]

end A199935

/-! ## A199935.P10707913037187322074

`A174618(2*n+1)+A130578(n+1)`
-/

namespace A199935.P10707913037187322074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (2 * n + 1) + A130578 (n + 1)

end

end A199935.P10707913037187322074

namespace A199935

/-- `A174618(2*n+1)+A130578(n+1)` -/
def P10707913037187322074.Spec : Prop :=
  ∀ n, P10707913037187322074.a n = A199935 (n + 2)

end A199935

/-! ## A199935.P8840448445514475951

`A130578(n+1)+A005252(n)-A010892(n)`
-/

namespace A199935.P8840448445514475951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130578 (n + 1) + (A005252 n - A010892 n)

end

end A199935.P8840448445514475951

namespace A199935

/-- `A130578(n+1)+A005252(n)-A010892(n)` -/
def P8840448445514475951.Spec : Prop :=
  ∀ n, P8840448445514475951.a n = A199935 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8840448445514475951.correct : P8840448445514475951.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199935] [A199935.P8840448445514475951.a, A199935.P9469126348743973828.a] [A005252, A005252.P10630166699166538222.a, A010892, A010892.P4802983290749115514.a, A130578, A130578.P5111612429403274779.a]

end A199935

/-! ## A199935.P11505400440328988849

`A014217(n+1)+A014217(n)-A108014(n+1)`
-/

namespace A199935.P11505400440328988849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 (n + 1) + (A014217 n - A108014 (n + 1))

end

end A199935.P11505400440328988849

namespace A199935

/-- `A014217(n+1)+A014217(n)-A108014(n+1)` -/
def P11505400440328988849.Spec : Prop :=
  ∀ n, P11505400440328988849.a n = A199935 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11505400440328988849.correct : P11505400440328988849.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199935] [A199935.P11505400440328988849.a, A199935.P9469126348743973828.a] [A014217, A014217.P8659512784406286938.a, A108014, A108014.P8563384080155378819.a]

end A199935

/-! ## A199935.P12872768515736057735

`A130578(n+1)+A130578(n+2)-A000071(n+2)`
-/

namespace A199935.P12872768515736057735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130578 (n + 1) + (A130578 (n + 2) - A000071 (n + 2))

end

end A199935.P12872768515736057735

namespace A199935

/-- `A130578(n+1)+A130578(n+2)-A000071(n+2)` -/
def P12872768515736057735.Spec : Prop :=
  ∀ n, P12872768515736057735.a n = A199935 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12872768515736057735.correct : P12872768515736057735.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199935] [A199935.P12872768515736057735.a, A199935.P9469126348743973828.a] [A000071, A000071.P17543778731970887199.a, A130578, A130578.P5111612429403274779.a, A000045, A000045.P11838749114346432762.a, A005252, A005252.P10630166699166538222.a]

end A199935

/-! ## A199935.P18410770680915972076

`A173714(n+1)-(A278718(2*n)+A278718(n+1))`
-/

namespace A199935.P18410770680915972076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (n + 1) - (A278718 (2 * n) + A278718 (n + 1))

end

end A199935.P18410770680915972076

namespace A199935

/-- `A173714(n+1)-(A278718(2*n)+A278718(n+1))` -/
def P18410770680915972076.Spec : Prop :=
  ∀ n, P18410770680915972076.a n = A199935 (n + 2)

end A199935

/-! ## A199935.P10894852480173109597

`A007039(n+2)/2-1`
-/

namespace A199935.P10894852480173109597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007039 (n + 2) : ℚ) / 2 - 1

end

end A199935.P10894852480173109597

namespace A199935

/-- `A007039(n+2)/2-1` -/
def P10894852480173109597.Spec : Prop :=
  ∀ n, P10894852480173109597.a n = (A199935 (n + 2) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10894852480173109597.correct : P10894852480173109597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199935] [A199935.P10894852480173109597.a, A199935.P9469126348743973828.a] [A007039, A007039.P410524086066766333.a]

end A199935

/-! ## A199935.P18402952494737155736

`∑[Δ[A007039(n+1)]/2]`
-/

namespace A199935.P18402952494737155736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007039 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199935.P18402952494737155736

namespace A199935

/-- `∑[Δ[A007039(n+1)]/2]` -/
def P18402952494737155736.Spec : Prop :=
  ∀ n, P18402952494737155736.a n = (A199935 (n + 2) : ℚ)

end A199935

/-! ## A199935.P17943199981523527928

`(A297661(n+2)-(n+4))/2`
-/

namespace A199935.P17943199981523527928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A297661 (n + 2) - (n + 4 : ℤ) : ℚ) / 2

end

end A199935.P17943199981523527928

namespace A199935

/-- `(A297661(n+2)-(n+4))/2` -/
def P17943199981523527928.Spec : Prop :=
  ∀ n, P17943199981523527928.a n = (A199935 (n + 2) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17943199981523527928.correct : P17943199981523527928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199935] [A199935.P17943199981523527928.a, A199935.P9469126348743973828.a] [A297661, A297661.P17704728327641608974.a]

end A199935

/-! ## A199935.P3669154657110920017

`∑[A108014(n)]-A108014(n)`
-/

namespace A199935.P3669154657110920017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A108014 n

end

end A199935.P3669154657110920017

namespace A199935

/-- `∑[A108014(n)]-A108014(n)` -/
def P3669154657110920017.Spec : Prop :=
  ∀ n, P3669154657110920017.a n = A199935 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3669154657110920017.correct : P3669154657110920017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199935] [A199935.P3669154657110920017.f1, A199935.P3669154657110920017.a, A199935.P9469126348743973828.a] [A108014, A108014.P8563384080155378819.a]

end A199935

/-! ## A199935.P1292679046196997440

`Δ[A108014(n+2)]-1`
-/

namespace A199935.P1292679046196997440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108014 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A199935.P1292679046196997440

namespace A199935

/-- `Δ[A108014(n+2)]-1` -/
def P1292679046196997440.Spec : Prop :=
  ∀ n, P1292679046196997440.a n = A199935 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1292679046196997440.correct : P1292679046196997440.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199935] [A199935.P1292679046196997440.f1, A199935.P1292679046196997440.a, A199935.P9469126348743973828.a] [A108014, A108014.P8563384080155378819.a]

end A199935

/-!
# A199937: Number of -2..2 arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199937, there is no canonical definition to state claims against.
-/

/-! ## A199937.P16900223220447323478

`A200159(n+1)+A200032(n+1)`
-/

namespace A199937.P16900223220447323478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200159 (n + 1) + A200032 (n + 1)

end

end A199937.P16900223220447323478

/-! ## A199937.P2373285012647789140

`A199943(∑[2+n])`
-/

namespace A199937.P2373285012647789140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199937.P2373285012647789140

/-! ## A199937.P18048809689369534298

`record[A199943(abs(A201163(n)))]`
-/

namespace A199937.P18048809689369534298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199937.P18048809689369534298

/-! ## A199937.P4942703620922773850

`record[A199943(A101881(n)+1)]`
-/

namespace A199937.P4942703620922773850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (A101881 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199937.P4942703620922773850

/-!
# A199938: Number of -3..3 arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199938, there is no canonical definition to state claims against.
-/

/-! ## A199938.P15404576288571801077

`A200160(n+1)+A200033(n+1)`
-/

namespace A199938.P15404576288571801077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200160 (n + 1) + A200033 (n + 1)

end

end A199938.P15404576288571801077

/-! ## A199938.P5231567534158004918

`A199943(1+∑[n+3])`
-/

namespace A199938.P5231567534158004918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199938.P5231567534158004918

/-! ## A199938.P4211494413775259988

`record[A199943(A198464(n+1))]`
-/

namespace A199938.P4211494413775259988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199938.P4211494413775259988

/-! ## A199938.P13908164662198495049

`record[A199943(lt[A199943(n+2), n])]`
-/

namespace A199938.P13908164662198495049
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199938.P13908164662198495049

/-! ## A199938.P15937168325343801530

`A200160(n+1)+A200038(∑[n+3]+1)`
-/

namespace A199938.P15937168325343801530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200160 (n + 1) + A200038 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199938.P15937168325343801530

/-!
# A199939: Number of -4..4 arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199939, there is no canonical definition to state claims against.
-/

/-! ## A199939.P10100912495614932995

`A199943(∑[n+4]+3)`
-/

namespace A199939.P10100912495614932995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A199939.P10100912495614932995

/-! ## A199939.P11136342259849670602

`A200161(n+1)+A200034(n+1)`
-/

namespace A199939.P11136342259849670602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200161 (n + 1) + A200034 (n + 1)

end

end A199939.P11136342259849670602

/-! ## A199939.P1749694160518998978

`A200161(n+1)+A200038(∑[n+4]+3)`
-/

namespace A199939.P1749694160518998978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200161 (n + 1) + A200038 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A199939.P1749694160518998978

/-! ## A199939.P6089684669014568068

`A200161(n+1)+and(-1, A200038(A141214(n+1)))`
-/

namespace A199939.P6089684669014568068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200161 (n + 1) + Int.land (-1) (A200038 (A141214 (n + 1)).toNat)

end

end A199939.P6089684669014568068

/-!
# A199940: Number of -5..5 arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199940, there is no canonical definition to state claims against.
-/

/-! ## A199940.P10547909184302856318

`A199943(Δ[A264443(n)])`
-/

namespace A199940.P10547909184302856318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (f1 (n + 1) - f1 n).toNat

end

end A199940.P10547909184302856318

/-!
# A199941: Number of -6..6 arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199941, there is no canonical definition to state claims against.
-/

/-! ## A199941.P3924440583267020657

`A199943(A052905(3+n))`
-/

namespace A199941.P3924440583267020657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (A052905 (3 + n)).toNat

end

end A199941.P3924440583267020657

/-!
# A199942: Number of -7..7 arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199942, there is no canonical definition to state claims against.
-/

/-! ## A199942.P46036104138825535

`A199943(A055999(n+4))`
-/

namespace A199942.P46036104138825535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (A055999 (n + 4)).toNat

end

end A199942.P46036104138825535

/-!
# A199943: T(n,k)=Number of -k..k arrays x(0..n-1) of n elements with zeroth through n-1st differences all nonzero.

The programs for A199943, there is no canonical definition to state claims against.
-/

/-! ## A199943.P4352629093913634446

`A200165(n+1)+A200038(n+1)`
-/

namespace A199943.P4352629093913634446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200165 (n + 1) + A200038 (n + 1)

end

end A199943.P4352629093913634446

/-! ## A199943.P16798174298619063668

`A000005(2*A079474(n+2)²)`
-/

namespace A199943.P16798174298619063668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * A079474 (n + 2) ^ 2).toNat

end

end A199943.P16798174298619063668

/-!
# A199944: Number of -n..n arrays x(0..2) of 3 elements with zeroth through 2nd differences all nonzero.

The programs for A199944, the canonical program `A199944.P17663334503313875701` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199944 has offset 1).

The definition of A199944 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199944.P4212477266051266649

`ogf((2+30x+38x^2+26x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A199944.P4212477266051266649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 30, 38, 26] [1, -3, 2, 2, -3, 1] n

end

end A199944.P4212477266051266649

namespace A199944

/-- `ogf((2+30x+38x^2+26x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P4212477266051266649.Spec : Prop :=
  ∀ n, P4212477266051266649.a n = A199944 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4212477266051266649.correct : P4212477266051266649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199944, Nat.add_sub_cancel, A199944.P4212477266051266649.a, A199944.P17663334503313875701.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A199944

/-! ## A199944.P17663334503313875701

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=2, a(1)=36, a(2)=142, a(3)=376, a(4)=778`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199944

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P17663334503313875701.Spec : Prop :=
  ∀ n, P17663334503313875701.a n = A199944 (n + 1)

theorem P17663334503313875701.correct : P17663334503313875701.Spec := by
  intro n
  simp only [A199944, Nat.add_sub_cancel]

end A199944

/-! ## A199944.P10895189024732885758

`A275543(1+n)+A016755(n)`
-/

namespace A199944.P10895189024732885758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (1 + n) + A016755 n

end

end A199944.P10895189024732885758

namespace A199944

/-- `A275543(1+n)+A016755(n)` -/
def P10895189024732885758.Spec : Prop :=
  ∀ n, P10895189024732885758.a n = A199944 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10895189024732885758.correct : P10895189024732885758.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A199944, Nat.add_sub_cancel, A199944.P10895189024732885758.a, A199944.P17663334503313875701.a, A016755, A016755.P5941101717872313811.a, A275543, A275543.P10676769887343348769.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A199944, Nat.add_sub_cancel, A199944.P10895189024732885758.a, A199944.P17663334503313875701.a, A016755, A016755.P5941101717872313811.a, A275543, A275543.P10676769887343348769.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A199944

/-! ## A199944.P15553053376522648049

`A200166(n+1)+A200039(n+1)`
-/

namespace A199944.P15553053376522648049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200166 (n + 1) + A200039 (n + 1)

end

end A199944.P15553053376522648049

namespace A199944

/-- `A200166(n+1)+A200039(n+1)` -/
def P15553053376522648049.Spec : Prop :=
  ∀ n, P15553053376522648049.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P16885868663704626846

`A007310(n+1)+or(1, A079588(n))`
-/

namespace A199944.P16885868663704626846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (n + 1) + Int.lor 1 (A079588 n)

end

end A199944.P16885868663704626846

namespace A199944

/-- `A007310(n+1)+or(1, A079588(n))` -/
def P16885868663704626846.Spec : Prop :=
  ∀ n, P16885868663704626846.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P10133423239666302550

`∑[A022144(A110654(n))+A010014(n)]`
-/

namespace A199944.P10133423239666302550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 (A110654 n).toNat + A010014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199944.P10133423239666302550

namespace A199944

/-- `∑[A022144(A110654(n))+A010014(n)]` -/
def P10133423239666302550.Spec : Prop :=
  ∀ n, P10133423239666302550.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P11185397714153946332

`A014681(n)+A103517(n)+A079588(n)`
-/

namespace A199944.P11185397714153946332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n + (A103517 n + A079588 n)

end

end A199944.P11185397714153946332

namespace A199944

/-- `A014681(n)+A103517(n)+A079588(n)` -/
def P11185397714153946332.Spec : Prop :=
  ∀ n, P11185397714153946332.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P2797830791231971475

`xor(1, A081423(2*n+1))+n`
-/

namespace A199944.P2797830791231971475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A081423 (2 * n + 1)) + (n : ℤ)

end

end A199944.P2797830791231971475

namespace A199944

/-- `xor(1, A081423(2*n+1))+n` -/
def P2797830791231971475.Spec : Prop :=
  ∀ n, P2797830791231971475.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P12918712940042139272

`A085786(2*n+1)+xor(1, n+1)`
-/

namespace A199944.P12918712940042139272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085786 (2 * n + 1) + (Nat.xor 1 (n + 1) : ℤ)

end

end A199944.P12918712940042139272

namespace A199944

/-- `A085786(2*n+1)+xor(1, n+1)` -/
def P12918712940042139272.Spec : Prop :=
  ∀ n, P12918712940042139272.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P14549784422654920687

`A098547(Δ[n²])-A275543(n)`
-/

namespace A199944.P14549784422654920687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098547 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A275543 n

end

end A199944.P14549784422654920687

namespace A199944

/-- `A098547(Δ[n²])-A275543(n)` -/
def P14549784422654920687.Spec : Prop :=
  ∀ n, P14549784422654920687.a n = A199944 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14549784422654920687.correct : P14549784422654920687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199944] [A199944.P14549784422654920687.f1, A199944.P14549784422654920687.a, A199944.P17663334503313875701.a] [A098547, A098547.P2884746087904860817.a, A275543, A275543.P10676769887343348769.a]

end A199944

/-! ## A199944.P12046136836023872428

`A130482(2*n+1)+A079588(n)`
-/

namespace A199944.P12046136836023872428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130482 (2 * n + 1) + A079588 n

end

end A199944.P12046136836023872428

namespace A199944

/-- `A130482(2*n+1)+A079588(n)` -/
def P12046136836023872428.Spec : Prop :=
  ∀ n, P12046136836023872428.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P10392633186799760575

`A275543(n+1)+A000578(2*n+1)`
-/

namespace A199944.P10392633186799760575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (n + 1) + A000578 (2 * n + 1)

end

end A199944.P10392633186799760575

namespace A199944

/-- `A275543(n+1)+A000578(2*n+1)` -/
def P10392633186799760575.Spec : Prop :=
  ∀ n, P10392633186799760575.a n = A199944 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10392633186799760575.correct : P10392633186799760575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A199944, Nat.add_sub_cancel, A199944.P10392633186799760575.a, A199944.P17663334503313875701.a, A000578, A000578.P12162961755414704816.a, A275543, A275543.P10676769887343348769.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A199944, Nat.add_sub_cancel, A199944.P10392633186799760575.a, A199944.P17663334503313875701.a, A000578, A000578.P12162961755414704816.a, A275543, A275543.P10676769887343348769.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A199944

/-! ## A199944.P12570752056488006636

`2*(A083364(2*n)+A059841(n+1))`
-/

namespace A199944.P12570752056488006636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A083364 (2 * n) + A059841 (n + 1))

end

end A199944.P12570752056488006636

namespace A199944

/-- `2*(A083364(2*n)+A059841(n+1))` -/
def P12570752056488006636.Spec : Prop :=
  ∀ n, P12570752056488006636.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P18082224971298930152

`A003485(2*n+1)+2*(n²+n)*A062545(2*n)`
-/

namespace A199944.P18082224971298930152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003485 (2 * n + 1) + (2 * (n ^ 2 + n) : ℤ) * A062545 (2 * n)

end

end A199944.P18082224971298930152

namespace A199944

/-- `A003485(2*n+1)+2*(n²+n)*A062545(2*n)` -/
def P18082224971298930152.Spec : Prop :=
  ∀ n, P18082224971298930152.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P16634197072966138005

`A079588(n)+A014681(3*n+2)`
-/

namespace A199944.P16634197072966138005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079588 n + A014681 (3 * n + 2)

end

end A199944.P16634197072966138005

namespace A199944

/-- `A079588(n)+A014681(3*n+2)` -/
def P16634197072966138005.Spec : Prop :=
  ∀ n, P16634197072966138005.a n = A199944 (n + 1)

end A199944

/-! ## A199944.P11544102354053531796

`A079588(n)+A000463(A091998(n+1))`
-/

namespace A199944.P11544102354053531796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079588 n + A000463 (A091998 (n + 1)).toNat

end

end A199944.P11544102354053531796

namespace A199944

/-- `A079588(n)+A000463(A091998(n+1))` -/
def P11544102354053531796.Spec : Prop :=
  ∀ n, P11544102354053531796.a n = A199944 (n + 1)

end A199944

/-!
# A199945: Number of -n..n arrays x(0..3) of 4 elements with zeroth through 3rd differences all nonzero.

The programs for A199945, there is no canonical definition to state claims against.
-/

/-! ## A199945.P6203383720696406668

`A200167(n+1)+A200040(n+1)`
-/

namespace A199945.P6203383720696406668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200167 (n + 1) + A200040 (n + 1)

end

end A199945.P6203383720696406668

/-! ## A199945.P702875266994435294

`A199943(∑[n+3]+7)`
-/

namespace A199945.P702875266994435294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A199945.P702875266994435294

/-! ## A199945.P8365800679712145898

`A200167(n+1)+A200038(∑[n+3]+7)`
-/

namespace A199945.P8365800679712145898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200167 (n + 1) + A200038 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A199945.P8365800679712145898

/-! ## A199945.P16430944607913355650

`A200165(A141214(n)+7)+A200040(n+1)`
-/

namespace A199945.P16430944607913355650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200165 (A141214 n + 7).toNat + A200040 (n + 1)

end

end A199945.P16430944607913355650

/-! ## A199945.P4809411910829106586

`A200165(A052905(n)+9)+A200040(n+1)`
-/

namespace A199945.P4809411910829106586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200165 (A052905 n + 9).toNat + A200040 (n + 1)

end

end A199945.P4809411910829106586

/-!
# A199946: Number of -n..n arrays x(0..4) of 5 elements with zeroth through 4th differences all nonzero.

The programs for A199946, there is no canonical definition to state claims against.
-/

/-! ## A199946.P18357082516631528326

`A200168(n+1)+A200041(n+1)`
-/

namespace A199946.P18357082516631528326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200168 (n + 1) + A200041 (n + 1)

end

end A199946.P18357082516631528326

/-! ## A199946.P5856139599711437215

`A199943(C(n+5, 2)+5)`
-/

namespace A199946.P5856139599711437215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (Nat.choose (n + 5) 2 + 5)

end

end A199946.P5856139599711437215

/-!
# A199947: Number of -n..n arrays x(0..5) of 6 elements with zeroth through 5th differences all nonzero.

The programs for A199947, there is no canonical definition to state claims against.
-/

/-! ## A199947.P11436567624114988251

`A200169(n+1)+A200042(n+1)`
-/

namespace A199947.P11436567624114988251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200169 (n + 1) + A200042 (n + 1)

end

end A199947.P11436567624114988251

/-! ## A199947.P10521712995143068827

`A199943(A056115(n)+21)`
-/

namespace A199947.P10521712995143068827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (A056115 n + 21).toNat

end

end A199947.P10521712995143068827

/-!
# A199948: Number of -n..n arrays x(0..6) of 7 elements with zeroth through 6th differences all nonzero.

The programs for A199948, there is no canonical definition to state claims against.
-/

/-! ## A199948.P12196865267878892207

`A200170(n+1)+A200043(n+1)`
-/

namespace A199948.P12196865267878892207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200170 (n + 1) + A200043 (n + 1)

end

end A199948.P12196865267878892207

/-! ## A199948.P975296560578763328

`A199943(A056119(n)+28)`
-/

namespace A199948.P975296560578763328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199943 (A056119 n + 28).toNat

end

end A199948.P975296560578763328

/-!
# A199968: a(n) = the smallest non-divisor h of n (1<h<n), or 0 if no such h exists.

The programs for A199968, there is no canonical definition to state claims against.
-/

/-! ## A199968.P9328428815619108918

`(A346563(n+1)+1)%(n+2)`
-/

namespace A199968.P9328428815619108918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346563 (n + 1) + 1) (n + 2 : ℤ)

end

end A199968.P9328428815619108918

/-! ## A199968.P14617633634744639266

`A007978(1+n)*A157928(n)`
-/

namespace A199968.P14617633634744639266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (1 + n) * A157928 n

end

end A199968.P14617633634744639266

/-! ## A199968.P8914064169611565745

`A007978(n+1)%A036059(n)`
-/

namespace A199968.P8914064169611565745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007978 (n + 1)) (A036059 n)

end

end A199968.P8914064169611565745

/-! ## A199968.P5522942216952313572

`lcm(A007978(n+1), A107393(n))`
-/

namespace A199968.P5522942216952313572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007978 (n + 1)) (A107393 n)

end

end A199968.P5522942216952313572

/-! ## A199968.P12410847987885274035

`and(A007978(n+1), A178615(n+1))`
-/

namespace A199968.P12410847987885274035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A178615 (n + 1))

end

end A199968.P12410847987885274035

/-! ## A199968.P12018983581442598258

`min(A007978(n+1), A024816(n+1))`
-/

namespace A199968.P12018983581442598258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A007978 (n + 1)) (A024816 (n + 1))

end

end A199968.P12018983581442598258

/-! ## A199968.P9865308569110335641

`min(A007978(n+1), A199969(n+1))`
-/

namespace A199968.P9865308569110335641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A007978 (n + 1)) (A199969 (n + 1))

end

end A199968.P9865308569110335641

/-! ## A199968.P15812335300009167447

`min(A007978(n+1), A213635(n+1))`
-/

namespace A199968.P15812335300009167447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A007978 (n + 1)) (A213635 (n + 1))

end

end A199968.P15812335300009167447

/-! ## A199968.P5204501188631739018

`and(A007978(n+1), A283651(n))`
-/

namespace A199968.P5204501188631739018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A283651 n)

end

end A199968.P5204501188631739018

/-! ## A199968.P14347037052602069704

`and(A007978(n+1), A284485(n))`
-/

namespace A199968.P14347037052602069704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A284485 n)

end

end A199968.P14347037052602069704

/-! ## A199968.P14777247992610887554

`and(A007978(n+1), A047859(n))`
-/

namespace A199968.P14777247992610887554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A047859 n)

end

end A199968.P14777247992610887554

/-! ## A199968.P11451624947825069035

`and(A007978(n+1), A195858(n))`
-/

namespace A199968.P11451624947825069035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A195858 n)

end

end A199968.P11451624947825069035

/-! ## A199968.P15239047904932458102

`and(A007978(n+1), A335560(n+1))`
-/

namespace A199968.P15239047904932458102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A335560 (n + 1))

end

end A199968.P15239047904932458102

/-! ## A199968.P8507880856410401139

`and(A007978(n+1), A267685(n))`
-/

namespace A199968.P8507880856410401139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A267685 n)

end

end A199968.P8507880856410401139

/-! ## A199968.P6114659405449991539

`and(A007978(n+1), A267886(n))`
-/

namespace A199968.P6114659405449991539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007978 (n + 1)) (A267886 n)

end

end A199968.P6114659405449991539

/-!
# A199969: a(n) = the greatest non-divisor h of n (1 < h < n), or 0 if no such h exists.

The programs for A199969, the canonical program `A199969.P6738852896646059288` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199969 has offset 1).

The definition of A199969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199969.P6738852896646059288

`n-char[1]`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199969

/-- `n-char[1]` -/
def P6738852896646059288.Spec : Prop :=
  ∀ n, P6738852896646059288.a n = A199969 (n + 1)

theorem P6738852896646059288.correct : P6738852896646059288.Spec := by
  intro n
  simp only [A199969, Nat.add_sub_cancel]

end A199969

/-!
# A199970: a(n) = the smallest number m with the smallest non-divisor n such that 1<n<m, or 0 if no such m exists.

The programs for A199970, there is no canonical definition to state claims against.
-/

/-! ## A199970.P16633366362474554339

`(C(2, n)+1)*A328449(n)`
-/

namespace A199970.P16633366362474554339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 n + 1 : ℤ) * A328449 n

end

end A199970.P16633366362474554339

/-! ## A199970.P14861822252735827624

`A261143(n)*A328449(n)`
-/

namespace A199970.P14861822252735827624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 n * A328449 n

end

end A199970.P14861822252735827624

/-! ## A199970.P8503701239858636941

`lcm(A027684(n), A328449(n))`
-/

namespace A199970.P8503701239858636941
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A027684 n) (A328449 n)

end

end A199970.P8503701239858636941

/-! ## A199970.P18250482417643831293

`A133620(A000040(n+2))*A328449(n)`
-/

namespace A199970.P18250482417643831293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133620 (A000040 (n + 2)).toNat * A328449 n

end

end A199970.P18250482417643831293

/-! ## A199970.P4238398958584402543

`A328449(n)+and(2, A195307(n+1))`
-/

namespace A199970.P4238398958584402543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328449 n + Int.land 2 (A195307 (n + 1))

end

end A199970.P4238398958584402543

/-!
# A199972: a(n) = the sum of GCQ_B(n, k) for 1 <= k <= n (see definition in comments).

The programs for A199972, the canonical program `A199972.P11261720317014425141` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199972 has offset 1).

The definition of A199972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199972.P11261720317014425141

`n²-(1-n)%(a(n-2)+1)` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199972

/-- `n²-(1-n)%(a(n-2)+1)` -/
def P11261720317014425141.Spec : Prop :=
  ∀ n, P11261720317014425141.a n = A199972 (n + 1)

theorem P11261720317014425141.correct : P11261720317014425141.Spec := by
  intro n
  simp only [A199972, Nat.add_sub_cancel]

end A199972

/-! ## A199972.P16444055660470068742

`n²-(1-n)*a(n-1)%2` with `a(0)=0, a(1)=0`
-/

namespace A199972.P16444055660470068742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  (n ^ 2 : ℤ) - (1 - (n : ℤ)) * Int.tmod (a (n - 1)) 2

end

end A199972.P16444055660470068742

namespace A199972

/-- `n²-(1-n)*a(n-1)%2` -/
def P16444055660470068742.Spec : Prop :=
  ∀ n, P16444055660470068742.a n = A199972 (n + 1)

end A199972

/-! ## A199972.P2371527739281380397

`n²+n-gcd(n, a(n-1)+2)` with `a(0)=0, a(1)=0`
-/

namespace A199972.P2371527739281380397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  (n ^ 2 + n : ℤ) - (Int.gcd (n : ℤ) (a (n - 1) + 2) : ℤ)

end

end A199972.P2371527739281380397

namespace A199972

/-- `n²+n-gcd(n, a(n-1)+2)` -/
def P2371527739281380397.Spec : Prop :=
  ∀ n, P2371527739281380397.a n = A199972 (n + 1)

end A199972

/-! ## A199972.P11318083666703093748

`∑[2*n]-A000005(gcd(n+1, a(n-1)))` with `a(0)=0`
-/

namespace A199972.P11318083666703093748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A000005 (Int.gcd (n + 1 : ℤ) (a (n - 1)))

end

end A199972.P11318083666703093748

namespace A199972

/-- `∑[2*n]-A000005(gcd(n+1, a(n-1)))` -/
def P11318083666703093748.Spec : Prop :=
  ∀ n, P11318083666703093748.a n = A199972 (n + 1)

end A199972

/-! ## A199972.P626754650566928841

`n²+n-A308628(A008706(n))`
-/

namespace A199972.P626754650566928841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℤ) - A308628 (A008706 n).toNat

end

end A199972.P626754650566928841

namespace A199972

/-- `n²+n-A308628(A008706(n))` -/
def P626754650566928841.Spec : Prop :=
  ∀ n, P626754650566928841.a n = A199972 (n + 1)

end A199972

/-! ## A199972.P2690528672964936188

`A002265(A273443(n)-A273429(n))`
-/

namespace A199972.P2690528672964936188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A273443 n - A273429 n).toNat

end

end A199972.P2690528672964936188

namespace A199972

/-- `A002265(A273443(n)-A273429(n))` -/
def P2690528672964936188.Spec : Prop :=
  ∀ n, P2690528672964936188.a n = A199972 (n + 1)

end A199972

/-!
# A199973: a(n) = the sum of LCQ_B(n, k) for 1 <= k <= n (see definition in comments).

The programs for A199973, there is no canonical definition to state claims against.
-/

/-! ## A199973.P5791854022991950775

`min(A199972(n+1), A199974(n+1))`
-/

namespace A199973.P5791854022991950775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A199972 (n + 1)) (A199974 (n + 1))

end

end A199973.P5791854022991950775

/-!
# A199975: Multiplicative digital root of n-th prime.

The programs for A199975, the canonical program `A199975.P5835484954865893985` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199975 has offset 1).

The definition of A199975 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A031347, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A199975.P5835484954865893985

`A031347(A000040(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A199975

/-- `A031347(A000040(n+1))` -/
def P5835484954865893985.Spec : Prop :=
  ∀ n, P5835484954865893985.a n = A199975 (n + 1)

theorem P5835484954865893985.correct : P5835484954865893985.Spec := by
  intro n
  simp only [A199975, Nat.add_sub_cancel]

end A199975

/-! ## A199975.P1257637473560561430

`A031347(p?[comp[n²]])`
-/

namespace A199975.P1257637473560561430
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031347 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A199975.P1257637473560561430

namespace A199975

/-- `A031347(p?[comp[n²]])` -/
def P1257637473560561430.Spec : Prop :=
  ∀ n, P1257637473560561430.a n = A199975 (n + 1)

end A199975

/-! ## A199975.P13283257195293758974

`A231817(p?[comp[n²]])`
-/

namespace A199975.P13283257195293758974
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231817 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A199975.P13283257195293758974

namespace A199975

/-- `A231817(p?[comp[n²]])` -/
def P13283257195293758974.Spec : Prop :=
  ∀ n, P13283257195293758974.a n = A199975 (n + 1)

end A199975

/-! ## A199975.P16414804068867118684

`A007954(A007954(A053666(A061762(A130858(n+1)))))`
-/

namespace A199975.P16414804068867118684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (A007954 (A053666 (A061762 (A130858 (n + 1)).toNat).toNat).toNat).toNat

end

end A199975.P16414804068867118684

namespace A199975

/-- `A007954(A007954(A053666(A061762(A130858(n+1)))))` -/
def P16414804068867118684.Spec : Prop :=
  ∀ n, P16414804068867118684.a n = A199975 (n + 1)

end A199975

/-! ## A199975.P6129064187913307015

`A007954(A007954(A007954(A107698(A053666(n+1)))))`
-/

namespace A199975.P6129064187913307015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (A007954 (A007954 (A107698 (A053666 (n + 1)).toNat).toNat).toNat).toNat

end

end A199975.P6129064187913307015

namespace A199975

/-- `A007954(A007954(A007954(A107698(A053666(n+1)))))` -/
def P6129064187913307015.Spec : Prop :=
  ∀ n, P6129064187913307015.a n = A199975 (n + 1)

end A199975

/-!
# A199976: Multiplicative digital root of n-th nonprime number.

The programs for A199976, the canonical program `A199976.P1804037163358375074` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199976 has offset 1).

The definition of A199976 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A031347, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A199976.P1804037163358375074

`A031347(A018252(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A199976

/-- `A031347(A018252(n+1))` -/
def P1804037163358375074.Spec : Prop :=
  ∀ n, P1804037163358375074.a n = A199976 (n + 1)

theorem P1804037163358375074.correct : P1804037163358375074.Spec := by
  intro n
  simp only [A199976, Nat.add_sub_cancel]

end A199976

/-! ## A199976.P6695990250668519134

`A031347(Δ[A051349(n)])`
-/

namespace A199976.P6695990250668519134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031347 (f1 (n + 1) - f1 n).toNat

end

end A199976.P6695990250668519134

namespace A199976

/-- `A031347(Δ[A051349(n)])` -/
def P6695990250668519134.Spec : Prop :=
  ∀ n, P6695990250668519134.a n = A199976 (n + 1)

end A199976

/-! ## A199976.P10300009644376579863

`A165957(A187829(n+1))`
-/

namespace A199976.P10300009644376579863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165957 (A187829 (n + 1)).toNat

end

end A199976.P10300009644376579863

namespace A199976

/-- `A165957(A187829(n+1))` -/
def P10300009644376579863.Spec : Prop :=
  ∀ n, P10300009644376579863.a n = A199976 (n + 1)

end A199976

/-!
# A199977: Primes whose multiplicative digital root is 0.

The programs for A199977, the canonical program `A199977.P16306248865376725054` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199977 has offset 1).

The definition of A199977 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7603 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199977.P16306248865376725054

`A045319(eq[0, A199975(n+1)])`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A199977

/-- `A045319(eq[0, A199975(n+1)])` -/
def P16306248865376725054.Spec : Prop :=
  ∀ n, P16306248865376725054.a n = A199977 (n + 1)

theorem P16306248865376725054.correct : P16306248865376725054.Spec := by
  intro n
  simp only [A199977, Nat.add_sub_cancel]

end A199977

/-! ## A199977.P7453504728277795839

`A065091(eq[0, A199975(1+n)])`
-/

namespace A199977.P7453504728277795839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199975 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199977.P7453504728277795839

namespace A199977

/-- `A065091(eq[0, A199975(1+n)])` -/
def P7453504728277795839.Spec : Prop :=
  ∀ n, P7453504728277795839.a n = A199977 (n + 1)

end A199977

/-! ## A199977.P5750945335155836095

`p?[A034048(n+1)]`
-/

namespace A199977.P5750945335155836095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A199977.P5750945335155836095

namespace A199977

/-- `p?[A034048(n+1)]` -/
def P5750945335155836095.Spec : Prop :=
  ∀ n, P5750945335155836095.a n = A199977 (n + 1)

end A199977

/-! ## A199977.P2961058859632272847

`filter[A034048(2+n), A010051(#)]`
-/

namespace A199977.P2961058859632272847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A199977.P2961058859632272847

namespace A199977

/-- `filter[A034048(2+n), A010051(#)]` -/
def P2961058859632272847.Spec : Prop :=
  ∀ n, P2961058859632272847.a n = A199977 (n + 1)

end A199977

/-! ## A199977.P11759060529584421676

`filter[A034048(n+2), A323153(#)]`
-/

namespace A199977.P11759060529584421676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A199977.P11759060529584421676

namespace A199977

/-- `filter[A034048(n+2), A323153(#)]` -/
def P11759060529584421676.Spec : Prop :=
  ∀ n, P11759060529584421676.a n = A199977 (n + 1)

end A199977

/-! ## A199977.P3682437640498138878

`∩[A000040(n+1), A034048(n+1)]`
-/

namespace A199977.P3682437640498138878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P3682437640498138878

namespace A199977

/-- `∩[A000040(n+1), A034048(n+1)]` -/
def P3682437640498138878.Spec : Prop :=
  ∀ n, (P3682437640498138878.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P742370679120045590

`∩[A004139(n+1), A034048(n+1)]`
-/

namespace A199977.P742370679120045590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P742370679120045590

namespace A199977

/-- `∩[A004139(n+1), A034048(n+1)]` -/
def P742370679120045590.Spec : Prop :=
  ∀ n, (P742370679120045590.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P9230914462027147930

`∩[A006005(n+1), A034048(n+1)]`
-/

namespace A199977.P9230914462027147930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P9230914462027147930

namespace A199977

/-- `∩[A006005(n+1), A034048(n+1)]` -/
def P9230914462027147930.Spec : Prop :=
  ∀ n, (P9230914462027147930.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P16668863973925945294

`∩[A008578(n+1), A034048(n+1)]`
-/

namespace A199977.P16668863973925945294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P16668863973925945294

namespace A199977

/-- `∩[A008578(n+1), A034048(n+1)]` -/
def P16668863973925945294.Spec : Prop :=
  ∀ n, (P16668863973925945294.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P9280410920904457065

`∩[A033946(n+1), A034048(n+1)]`
-/

namespace A199977.P9280410920904457065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P9280410920904457065

namespace A199977

/-- `∩[A033946(n+1), A034048(n+1)]` -/
def P9280410920904457065.Spec : Prop :=
  ∀ n, (P9280410920904457065.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P7094137445427399850

`∩[A034048(n+1), A045319(n+1)]`
-/

namespace A199977.P7094137445427399850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P7094137445427399850

namespace A199977

/-- `∩[A034048(n+1), A045319(n+1)]` -/
def P7094137445427399850.Spec : Prop :=
  ∀ n, (P7094137445427399850.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P11191487581573358799

`∩[A034048(n+1), A045344(n+1)]`
-/

namespace A199977.P11191487581573358799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P11191487581573358799

namespace A199977

/-- `∩[A034048(n+1), A045344(n+1)]` -/
def P11191487581573358799.Spec : Prop :=
  ∀ n, (P11191487581573358799.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P8563739564504934713

`∩[A034048(n+1), A046022(n+1)]`
-/

namespace A199977.P8563739564504934713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P8563739564504934713

namespace A199977

/-- `∩[A034048(n+1), A046022(n+1)]` -/
def P8563739564504934713.Spec : Prop :=
  ∀ n, (P8563739564504934713.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P4027378709505578171

`∩[A034048(n+1), A051948(n+1)]`
-/

namespace A199977.P4027378709505578171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P4027378709505578171

namespace A199977

/-- `∩[A034048(n+1), A051948(n+1)]` -/
def P4027378709505578171.Spec : Prop :=
  ∀ n, (P4027378709505578171.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P2896873124691759153

`∩[A034048(n+1), A053813(n+1)]`
-/

namespace A199977.P2896873124691759153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P2896873124691759153

namespace A199977

/-- `∩[A034048(n+1), A053813(n+1)]` -/
def P2896873124691759153.Spec : Prop :=
  ∀ n, (P2896873124691759153.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P12857624410850005443

`∩[A034048(n+1), A065091(n+1)]`
-/

namespace A199977.P12857624410850005443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P12857624410850005443

namespace A199977

/-- `∩[A034048(n+1), A065091(n+1)]` -/
def P12857624410850005443.Spec : Prop :=
  ∀ n, (P12857624410850005443.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P16828148837855168621

`∩[A034048(n+1), A065396(n+1)]`
-/

namespace A199977.P16828148837855168621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P16828148837855168621

namespace A199977

/-- `∩[A034048(n+1), A065396(n+1)]` -/
def P16828148837855168621.Spec : Prop :=
  ∀ n, (P16828148837855168621.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P10901847073976643165

`∩[A034048(n+1), A067126(n+1)]`
-/

namespace A199977.P10901847073976643165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P10901847073976643165

namespace A199977

/-- `∩[A034048(n+1), A067126(n+1)]` -/
def P10901847073976643165.Spec : Prop :=
  ∀ n, (P10901847073976643165.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P14101156064272305095

`∩[A034048(n+1), A071621(n+1)]`
-/

namespace A199977.P14101156064272305095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P14101156064272305095

namespace A199977

/-- `∩[A034048(n+1), A071621(n+1)]` -/
def P14101156064272305095.Spec : Prop :=
  ∀ n, (P14101156064272305095.a n : ℤ) = A199977 (n + 1)

end A199977

/-! ## A199977.P8100969729206234755

`∩[A034048(n+1), A161346(n+1)]`
-/

namespace A199977.P8100969729206234755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199977.P8100969729206234755

namespace A199977

/-- `∩[A034048(n+1), A161346(n+1)]` -/
def P8100969729206234755.Spec : Prop :=
  ∀ n, (P8100969729206234755.a n : ℤ) = A199977 (n + 1)

end A199977

/-!
# A199978: Nonprime numbers whose multiplicative digital root is 0.

The programs for A199978, the canonical program `A199978.P6098248734291982229` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199978 has offset 1).

The definition of A199978 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9027 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199978.P6098248734291982229

`filter[A034048(n+2), A005171(#)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A199978

/-- `filter[A034048(n+2), A005171(#)]` -/
def P6098248734291982229.Spec : Prop :=
  ∀ n, P6098248734291982229.a n = A199978 (n + 1)

theorem P6098248734291982229.correct : P6098248734291982229.Spec := by
  intro n
  simp only [A199978, Nat.add_sub_cancel]

end A199978

/-! ## A199978.P7976696100936270970

`filter[A034048(n+2), A066247(#)]`
-/

namespace A199978.P7976696100936270970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199978.P7976696100936270970

namespace A199978

/-- `filter[A034048(n+2), A066247(#)]` -/
def P7976696100936270970.Spec : Prop :=
  ∀ n, P7976696100936270970.a n = A199978 (n + 1)

end A199978

/-! ## A199978.P15383329697256546293

`∩[A002808(n+1), A034048(n+1)]`
-/

namespace A199978.P15383329697256546293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199978.P15383329697256546293

namespace A199978

/-- `∩[A002808(n+1), A034048(n+1)]` -/
def P15383329697256546293.Spec : Prop :=
  ∀ n, (P15383329697256546293.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P15626826604634389278

`∩[A018252(n+1), A034048(n+1)]`
-/

namespace A199978.P15626826604634389278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199978.P15626826604634389278

namespace A199978

/-- `∩[A018252(n+1), A034048(n+1)]` -/
def P15626826604634389278.Spec : Prop :=
  ∀ n, (P15626826604634389278.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P8477995097769927695

`∩[A034048(n+1), A176423(n+1)]`
-/

namespace A199978.P8477995097769927695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199978.P8477995097769927695

namespace A199978

/-- `∩[A034048(n+1), A176423(n+1)]` -/
def P8477995097769927695.Spec : Prop :=
  ∀ n, (P8477995097769927695.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P9419815963314342907

`A002808(eq[0, A199976(n+1)])`
-/

namespace A199978.P9419815963314342907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199978.P9419815963314342907

namespace A199978

/-- `A002808(eq[0, A199976(n+1)])` -/
def P9419815963314342907.Spec : Prop :=
  ∀ n, P9419815963314342907.a n = A199978 (n + 1)

end A199978

/-! ## A199978.P7927207868921723387

`A056653(eq[0, A199976(n+1)])`
-/

namespace A199978.P7927207868921723387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199978.P7927207868921723387

namespace A199978

/-- `A056653(eq[0, A199976(n+1)])` -/
def P7927207868921723387.Spec : Prop :=
  ∀ n, P7927207868921723387.a n = A199978 (n + 1)

end A199978

/-! ## A199978.P12148690181082769122

`∩[A034048(n+1), A056653(n+1)]`
-/

namespace A199978.P12148690181082769122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199978.P12148690181082769122

namespace A199978

/-- `∩[A034048(n+1), A056653(n+1)]` -/
def P12148690181082769122.Spec : Prop :=
  ∀ n, (P12148690181082769122.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P13824068930691679426

`∩[A034048(n+1), A065090(n+1)]`
-/

namespace A199978.P13824068930691679426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199978.P13824068930691679426

namespace A199978

/-- `∩[A034048(n+1), A065090(n+1)]` -/
def P13824068930691679426.Spec : Prop :=
  ∀ n, (P13824068930691679426.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P15936482755017220251

`∩[A034048(n+1), A171581(n+1)]`
-/

namespace A199978.P15936482755017220251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199978.P15936482755017220251

namespace A199978

/-- `∩[A034048(n+1), A171581(n+1)]` -/
def P15936482755017220251.Spec : Prop :=
  ∀ n, (P15936482755017220251.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P10974539264214377051

`lt[A031347(n), A107393(n)]`
-/

namespace A199978.P10974539264214377051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031347 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A199978.P10974539264214377051

namespace A199978

/-- `lt[A031347(n), A107393(n)]` -/
def P10974539264214377051.Spec : Prop :=
  ∀ n, (P10974539264214377051.a n : ℤ) = A199978 (n + 1)

end A199978

/-! ## A199978.P16556455046640763666

`record[A191558(A034048(n+2))]`
-/

namespace A199978.P16556455046640763666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A034048 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199978.P16556455046640763666

namespace A199978

/-- `record[A191558(A034048(n+2))]` -/
def P16556455046640763666.Spec : Prop :=
  ∀ n, P16556455046640763666.a n = A199978 (n + 1)

end A199978

/-!
# A199979: Nonprime numbers whose multiplicative digital root is 1.

The programs for A199979, there is no canonical definition to state claims against.
-/

/-! ## A199979.P2924691434379201346

`A000042(A179005(n+2))`
-/

namespace A199979.P2924691434379201346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A179005 (n + 2)).toNat

end

end A199979.P2924691434379201346

/-! ## A199979.P10163257024284991633

`record[A000042(n+1)%A036229(n+1)]`
-/

namespace A199979.P10163257024284991633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A036229 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199979.P10163257024284991633

/-! ## A199979.P1814653034592562526

`record[A002275(n+1)%A036229(n+1)]`
-/

namespace A199979.P1814653034592562526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002275 (n + 1)) (A036229 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199979.P1814653034592562526

/-! ## A199979.P11710772058071048784

`record[A214676(A089088(n))]`
-/

namespace A199979.P11710772058071048784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214676 (A089088 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199979.P11710772058071048784

/-! ## A199979.P10155976353387550264

`record[A214676(A002808(n+1))]`
-/

namespace A199979.P10155976353387550264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214676 (A002808 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199979.P10155976353387550264

/-!
# A199980: Primes whose multiplicative digital root is 2.

The programs for A199980, there is no canonical definition to state claims against.
-/

/-! ## A199980.P1295261102910262943

`p?[A034049(n+1)]`
-/

namespace A199980.P1295261102910262943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A199980.P1295261102910262943

/-! ## A199980.P11998866808521246519

`∩[A034049(n+1), A117159(n+1)]`
-/

namespace A199980.P11998866808521246519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117159 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P11998866808521246519

/-! ## A199980.P14796828525622280394

`∩[A034049(n+1), A386323(n+1)]`
-/

namespace A199980.P14796828525622280394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386323 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P14796828525622280394

/-! ## A199980.P11221494314234487377

`∩[A034049(n+1), A038613(n+1)]`
-/

namespace A199980.P11221494314234487377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P11221494314234487377

/-! ## A199980.P1001403962603084125

`∩[A034049(n+1), A038618(n+1)]`
-/

namespace A199980.P1001403962603084125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P1001403962603084125

/-! ## A199980.P11634115521054891566

`record[A020639(A034049(n+4))]`
-/

namespace A199980.P11634115521054891566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A034049 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199980.P11634115521054891566

/-! ## A199980.P12058261914075765614

`filter[A034049(n+1), A010051(#)]`
-/

namespace A199980.P12058261914075765614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A199980.P12058261914075765614

/-! ## A199980.P13058561329125518934

`A000040(eq[2, A199975(n+1)]+1)`
-/

namespace A199980.P13058561329125518934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A199980.P13058561329125518934

/-! ## A199980.P15158762020915308598

`A008578(eq[2, A199975(n+1)]+2)`
-/

namespace A199980.P15158762020915308598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A199980.P15158762020915308598

/-! ## A199980.P13470176154916748717

`∩[A000040(n+1), A034049(n+1)]`
-/

namespace A199980.P13470176154916748717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P13470176154916748717

/-! ## A199980.P1244031414944328494

`∩[A008578(n+1), A034049(n+1)]`
-/

namespace A199980.P1244031414944328494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P1244031414944328494

/-! ## A199980.P850811508729347601

`∩[A034049(n+1), A045319(n+1)]`
-/

namespace A199980.P850811508729347601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P850811508729347601

/-! ## A199980.P3404118055363058872

`∩[A034049(n+1), A045344(n+1)]`
-/

namespace A199980.P3404118055363058872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P3404118055363058872

/-! ## A199980.P14610211808424816146

`∩[A034049(n+1), A046022(n+1)]`
-/

namespace A199980.P14610211808424816146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P14610211808424816146

/-! ## A199980.P151194004723718478

`∩[A034049(n+1), A051948(n+1)]`
-/

namespace A199980.P151194004723718478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P151194004723718478

/-! ## A199980.P18307605304283033775

`∩[A034049(n+1), A062972(n+1)]`
-/

namespace A199980.P18307605304283033775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P18307605304283033775

/-! ## A199980.P13768481671194384993

`∩[A034049(n+1), A066050(n+1)]`
-/

namespace A199980.P13768481671194384993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P13768481671194384993

/-! ## A199980.P12922302244471800780

`∩[A034049(n+1), A067126(n+1)]`
-/

namespace A199980.P12922302244471800780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P12922302244471800780

/-! ## A199980.P9635494044270233032

`∩[A034049(n+1), A067133(n+1)]`
-/

namespace A199980.P9635494044270233032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P9635494044270233032

/-! ## A199980.P2772709295535412707

`∩[A034049(n+1), A097605(n+1)]`
-/

namespace A199980.P2772709295535412707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097605 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199980.P2772709295535412707

/-!
# A199981: Composite numbers whose multiplicative digital root is 2.

The programs for A199981, there is no canonical definition to state claims against.
-/

/-! ## A199981.P3894105495452947824

`filter[A034049(1+n), A005171(#)]`
-/

namespace A199981.P3894105495452947824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199981.P3894105495452947824

/-! ## A199981.P7450545925711269238

`filter[A034049(1+n), A066247(#)]`
-/

namespace A199981.P7450545925711269238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199981.P7450545925711269238

/-! ## A199981.P9822751545502956538

`filter[A034049(1+n), A202238(#)]`
-/

namespace A199981.P9822751545502956538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A199981.P9822751545502956538

/-! ## A199981.P10687465059449272250

`∩[A002808(n+1), A034049(n+1)]`
-/

namespace A199981.P10687465059449272250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P10687465059449272250

/-! ## A199981.P4764985272732940277

`∩[A018252(n+1), A034049(n+1)]`
-/

namespace A199981.P4764985272732940277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P4764985272732940277

/-! ## A199981.P6565003311740363705

`∩[A034049(n+1), A141468(n+1)]`
-/

namespace A199981.P6565003311740363705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P6565003311740363705

/-! ## A199981.P621484462745921144

`∩[A034049(n+1), A259315(n+1)]`
-/

namespace A199981.P621484462745921144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P621484462745921144

/-! ## A199981.P6076844514149419680

`∩[A034049(n+1), A062973(n+1)]`
-/

namespace A199981.P6076844514149419680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062973 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P6076844514149419680

/-! ## A199981.P9927024931046893342

`∩[A034049(n+1), A343311(n+1)]`
-/

namespace A199981.P9927024931046893342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P9927024931046893342

/-! ## A199981.P11617686334976723889

`∩[A034049(n+1), A387319(n+1)]`
-/

namespace A199981.P11617686334976723889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P11617686334976723889

/-! ## A199981.P14066349279413322869

`A002808(eq[2, A199976(n+1)])`
-/

namespace A199981.P14066349279413322869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199981.P14066349279413322869

/-! ## A199981.P5899868038203619636

`A056653(eq[2, A199976(n+1)])`
-/

namespace A199981.P5899868038203619636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199981.P5899868038203619636

/-! ## A199981.P9030631058361718107

`∩[A034049(n+1), A056653(n+1)]`
-/

namespace A199981.P9030631058361718107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P9030631058361718107

/-! ## A199981.P15927450964827060878

`∩[A034049(n+1), A176423(n+1)]`
-/

namespace A199981.P15927450964827060878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199981.P15927450964827060878

/-! ## A199981.P17663365211792371901

`eq[2, A055671(n)+A031347(n)]`
-/

namespace A199981.P17663365211792371901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n + A031347 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199981.P17663365211792371901

/-! ## A199981.P15909156183719708091

`eq[2, A055672(n)+A031347(n)]`
-/

namespace A199981.P15909156183719708091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 n + A031347 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199981.P15909156183719708091

/-! ## A199981.P8794898415260672430

`lt[(2-A031347(n))², A107393(n)]`
-/

namespace A199981.P8794898415260672430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A031347 n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A199981.P8794898415260672430

/-! ## A199981.P13396830771129424588

`eq[2, A031347(A191558(n+1))]+1`
-/

namespace A199981.P13396830771129424588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031347 (A191558 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A199981.P13396830771129424588

/-!
# A199982: Composite numbers with digital product = 3.

The programs for A199982, there is no canonical definition to state claims against.
-/

/-! ## A199982.P4311017572662613648

`filter[A034050(n+1), A005171(#)]`
-/

namespace A199982.P4311017572662613648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199982.P4311017572662613648

/-! ## A199982.P10067958038731737504

`filter[A034050(n+1), A323162(#)]`
-/

namespace A199982.P10067958038731737504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A199982.P10067958038731737504

/-!
# A199983: Primes whose multiplicative digital root is 4.

The programs for A199983, there is no canonical definition to state claims against.
-/

/-! ## A199983.P4289186587475358336

`p?[A034051(n+1)]`
-/

namespace A199983.P4289186587475358336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A199983.P4289186587475358336

/-! ## A199983.P12615280303111945708

`p?[record[A034051(A292266(n))]]`
-/

namespace A199983.P12615280303111945708
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (A292266 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A199983.P12615280303111945708

/-! ## A199983.P9180432009152226809

`∩[A034051(n+1), A386323(n+1)]`
-/

namespace A199983.P9180432009152226809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386323 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P9180432009152226809

/-! ## A199983.P292768286687006180

`∩[A034051(n+1), A038613(n+1)]`
-/

namespace A199983.P292768286687006180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P292768286687006180

/-! ## A199983.P17197924589686227686

`∩[A034051(n+1), A038618(n+1)]`
-/

namespace A199983.P17197924589686227686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P17197924589686227686

/-! ## A199983.P2126035228716485437

`filter[A034051(n+1), A010051(#)]`
-/

namespace A199983.P2126035228716485437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A199983.P2126035228716485437

/-! ## A199983.P3836155997064528314

`filter[A034051(n+2), A355937(#)]`
-/

namespace A199983.P3836155997064528314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A199983.P3836155997064528314

/-! ## A199983.P10139778659887339721

`∩[A000040(n+1), A034051(n+1)]`
-/

namespace A199983.P10139778659887339721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P10139778659887339721

/-! ## A199983.P15134545990118844276

`∩[A004139(n+1), A034051(n+1)]`
-/

namespace A199983.P15134545990118844276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P15134545990118844276

/-! ## A199983.P6763285191255506490

`∩[A006005(n+1), A034051(n+1)]`
-/

namespace A199983.P6763285191255506490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P6763285191255506490

/-! ## A199983.P5419829656402406085

`∩[A008578(n+1), A034051(n+1)]`
-/

namespace A199983.P5419829656402406085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P5419829656402406085

/-! ## A199983.P7031778453866270408

`∩[A033946(n+1), A034051(n+1)]`
-/

namespace A199983.P7031778453866270408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P7031778453866270408

/-! ## A199983.P17662015227014164039

`∩[A034051(n+1), A045319(n+1)]`
-/

namespace A199983.P17662015227014164039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P17662015227014164039

/-! ## A199983.P8708986878252692764

`∩[A034051(n+1), A045344(n+1)]`
-/

namespace A199983.P8708986878252692764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P8708986878252692764

/-! ## A199983.P10875283534009004329

`∩[A034051(n+1), A050150(n+1)]`
-/

namespace A199983.P10875283534009004329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P10875283534009004329

/-! ## A199983.P1642744421526735709

`∩[A034051(n+1), A053813(n+1)]`
-/

namespace A199983.P1642744421526735709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P1642744421526735709

/-! ## A199983.P1894437821159636659

`∩[A034051(n+1), A060634(n+1)]`
-/

namespace A199983.P1894437821159636659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P1894437821159636659

/-! ## A199983.P3834642897834092094

`∩[A034051(n+1), A062090(n+1)]`
-/

namespace A199983.P3834642897834092094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P3834642897834092094

/-! ## A199983.P13035209517280428300

`∩[A034051(n+1), A065091(n+1)]`
-/

namespace A199983.P13035209517280428300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P13035209517280428300

/-! ## A199983.P1823073687918527735

`∩[A034051(n+1), A065396(n+1)]`
-/

namespace A199983.P1823073687918527735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199983.P1823073687918527735

/-!
# A199984: Composite numbers whose multiplicative digital root is 4.

The programs for A199984, there is no canonical definition to state claims against.
-/

/-! ## A199984.P4081988040001390195

`filter[A034051(n+1), A005171(#)]`
-/

namespace A199984.P4081988040001390195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199984.P4081988040001390195

/-! ## A199984.P12983648921518541342

`filter[A034051(1+n), A066247(#)]`
-/

namespace A199984.P12983648921518541342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199984.P12983648921518541342

/-! ## A199984.P16390173118458136516

`∩[A002808(n+1), A034051(n+1)]`
-/

namespace A199984.P16390173118458136516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P16390173118458136516

/-! ## A199984.P18094288822217465924

`∩[A018252(n+1), A034051(n+1)]`
-/

namespace A199984.P18094288822217465924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P18094288822217465924

/-! ## A199984.P5614552321542078186

`∩[A034051(n+1), A141468(n+1)]`
-/

namespace A199984.P5614552321542078186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P5614552321542078186

/-! ## A199984.P4379642518731691946

`∩[A034051(n+1), A259315(n+1)]`
-/

namespace A199984.P4379642518731691946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P4379642518731691946

/-! ## A199984.P4623281227834151355

`A002808(eq[4, A199976(n+1)])`
-/

namespace A199984.P4623281227834151355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199984.P4623281227834151355

/-! ## A199984.P157589609347965440

`∩[A034051(n+1), A065090(n+1)]`
-/

namespace A199984.P157589609347965440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P157589609347965440

/-! ## A199984.P1447796648768692987

`∩[A034051(n+1), A171581(n+1)]`
-/

namespace A199984.P1447796648768692987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P1447796648768692987

/-! ## A199984.P13604665851160718194

`∩[A034051(n+1), A173905(n+1)]`
-/

namespace A199984.P13604665851160718194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199984.P13604665851160718194

/-! ## A199984.P4303038633328787958

`record[A191558(A034051(n+1))]`
-/

namespace A199984.P4303038633328787958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A034051 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199984.P4303038633328787958

/-! ## A199984.P16423367577280366545

`eq[4, A055672(n)+A031347(n)]`
-/

namespace A199984.P16423367577280366545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 n + A031347 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199984.P16423367577280366545

/-! ## A199984.P8920236837470794946

`eq[(A055671(n)+2)², A031347(n)]`
-/

namespace A199984.P8920236837470794946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A055671 n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031347 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199984.P8920236837470794946

/-!
# A199985: Numbers with digital product = 5.

The programs for A199985, the canonical program `A199985.P15200555582612975294` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199985 has offset 1).

The definition of A199985 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199985.P15200555582612975294

`2*A034050(n+1)-A131664(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A199985

/-- `2*A034050(n+1)-A131664(n+1)` -/
def P15200555582612975294.Spec : Prop :=
  ∀ n, P15200555582612975294.a n = A199985 (n + 1)

theorem P15200555582612975294.correct : P15200555582612975294.Spec := by
  intro n
  simp only [A199985, Nat.add_sub_cancel]

end A199985

/-! ## A199985.P15520225168914901660

`A034050(n+1)+2*A011557(A002262(n))`
-/

namespace A199985.P15520225168914901660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1) + 2 * A011557 (A002262 n).toNat

end

end A199985.P15520225168914901660

namespace A199985

/-- `A034050(n+1)+2*A011557(A002262(n))` -/
def P15520225168914901660.Spec : Prop :=
  ∀ n, P15520225168914901660.a n = A199985 (n + 1)

end A199985

/-! ## A199985.P12978721446632958014

`(A034054(n+1)+A034050(n+1))/2`
-/

namespace A199985.P12978721446632958014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034054 (n + 1) + A034050 (n + 1) : ℚ) / 2

end

end A199985.P12978721446632958014

namespace A199985

/-- `(A034054(n+1)+A034050(n+1))/2` -/
def P12978721446632958014.Spec : Prop :=
  ∀ n, P12978721446632958014.a n = (A199985 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12978721446632958014.correct : P12978721446632958014.Spec := by
  intro n
  simp only [A199985, Nat.add_sub_cancel, A199985.P12978721446632958014.a, A199985.P15200555582612975294.a, A034050, A034050.P15289769784533318971.a, A034054, A034054.P15306153571953073182.a, A131664, A131664.P12941882996310743922.a, A199986, A199986.P499890319884036768.f1, A199986.P499890319884036768.a, A279891, A279891.P11915647867805557395.a, A287468, A287468.P8608159567382229639.a, A061579, A061579.P7462537595056690109.a, A071762, A071762.P10622872981181749292.a, A002275, A002275.P11331712682657475845.a, A003056, A003056.P5318256527314048597.a, A010054, A010054.P18347828677204923252.a, A025581, A025581.P16112744757063613497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A199985

/-! ## A199985.P18027668696027225384

`A028842(4*(n+1)-1)`
-/

namespace A199985.P18027668696027225384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (4 * (n + 1) - 1)

end

end A199985.P18027668696027225384

namespace A199985

/-- `A028842(4*(n+1)-1)` -/
def P18027668696027225384.Spec : Prop :=
  ∀ n, P18027668696027225384.a n = A199985 (n + 1)

end A199985

/-! ## A199985.P2330274154888346670

`A034050(n+1)+2*A007088(A059268(n))`
-/

namespace A199985.P2330274154888346670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1) + 2 * A007088 (A059268 n).toNat

end

end A199985.P2330274154888346670

namespace A199985

/-- `A034050(n+1)+2*A007088(A059268(n))` -/
def P2330274154888346670.Spec : Prop :=
  ∀ n, P2330274154888346670.a n = A199985 (n + 1)

end A199985

/-! ## A199985.P4874589333470034329

`A276037(A099628(n+1))`
-/

namespace A199985.P4874589333470034329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276037 (A099628 (n + 1)).toNat

end

end A199985.P4874589333470034329

namespace A199985

/-- `A276037(A099628(n+1))` -/
def P4874589333470034329.Spec : Prop :=
  ∀ n, P4874589333470034329.a n = A199985 (n + 1)

end A199985

/-! ## A199985.P4795486594048496681

`∩[A028842(n+1), A276037(n+1)]`
-/

namespace A199985.P4795486594048496681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276037 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199985.P4795486594048496681

namespace A199985

/-- `∩[A028842(n+1), A276037(n+1)]` -/
def P4795486594048496681.Spec : Prop :=
  ∀ n, (P4795486594048496681.a n : ℤ) = A199985 (n + 1)

end A199985

/-!
# A199986: Numbers with digital product = 2.

The programs for A199986, the canonical program `A199986.P499890319884036768` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199986 has offset 1).

The definition of A199986 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199986.P499890319884036768

`record[A071762(A061579(n+1))]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A199986

/-- `record[A071762(A061579(n+1))]` -/
def P499890319884036768.Spec : Prop :=
  ∀ n, P499890319884036768.a n = A199986 (n + 1)

theorem P499890319884036768.correct : P499890319884036768.Spec := by
  intro n
  simp only [A199986, Nat.add_sub_cancel]

end A199986

/-! ## A199986.P14676760789672232720

`A071762(A061579(n+row(n)+1))`
-/

namespace A199986.P14676760789672232720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071762 (A061579 (n + (SequenceMachineLib.triRow n + 1))).toNat

end

end A199986.P14676760789672232720

namespace A199986

/-- `A071762(A061579(n+row(n)+1))` -/
def P14676760789672232720.Spec : Prop :=
  ∀ n, P14676760789672232720.a n = A199986 (n + 1)

end A199986

/-! ## A199986.P12780044583256437342

`(A131664(1+n)+A034050(n+1))/2`
-/

namespace A199986.P12780044583256437342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131664 (1 + n) + A034050 (n + 1) : ℚ) / 2

end

end A199986.P12780044583256437342

namespace A199986

/-- `(A131664(1+n)+A034050(n+1))/2` -/
def P12780044583256437342.Spec : Prop :=
  ∀ n, P12780044583256437342.a n = (A199986 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12780044583256437342.correct : P12780044583256437342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199986] [A199986.P12780044583256437342.a, A199986.P499890319884036768.f1, A199986.P499890319884036768.a] [A034050, A034050.P15289769784533318971.a, A061579, A061579.P7462537595056690109.a, A071762, A071762.P10622872981181749292.a, A131664, A131664.P12941882996310743922.a, A002275, A002275.P11331712682657475845.a, A003056, A003056.P5318256527314048597.a, A010054, A010054.P18347828677204923252.a, A025581, A025581.P16112744757063613497.a, A279891, A279891.P11915647867805557395.a, A287468, A287468.P8608159567382229639.a, A005369, A005369.P10796159359873341658.a]

end A199986

/-! ## A199986.P1830862739740261540

`A131664(1+n)+A011557(A002262(n))`
-/

namespace A199986.P1830862739740261540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131664 (1 + n) + A011557 (A002262 n).toNat

end

end A199986.P1830862739740261540

namespace A199986

/-- `A131664(1+n)+A011557(A002262(n))` -/
def P1830862739740261540.Spec : Prop :=
  ∀ n, P1830862739740261540.a n = A199986 (n + 1)

end A199986

/-! ## A199986.P16142774004744441011

`A034050(n+1)-A011557(A002262(n))`
-/

namespace A199986.P16142774004744441011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1) - A011557 (A002262 n).toNat

end

end A199986.P16142774004744441011

namespace A199986

/-- `A034050(n+1)-A011557(A002262(n))` -/
def P16142774004744441011.Spec : Prop :=
  ∀ n, P16142774004744441011.a n = A199986 (n + 1)

end A199986

/-! ## A199986.P11856961457499637822

`A028842(4*(n+1)-3)`
-/

namespace A199986.P11856961457499637822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (4 * (n + 1) - 3)

end

end A199986.P11856961457499637822

namespace A199986

/-- `A028842(4*(n+1)-3)` -/
def P11856961457499637822.Spec : Prop :=
  ∀ n, P11856961457499637822.a n = A199986 (n + 1)

end A199986

/-! ## A199986.P15805919494338943572

`A034050(n+1)-A007088(A059268(n))`
-/

namespace A199986.P15805919494338943572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1) - A007088 (A059268 n).toNat

end

end A199986.P15805919494338943572

namespace A199986

/-- `A034050(n+1)-A007088(A059268(n))` -/
def P15805919494338943572.Spec : Prop :=
  ∀ n, P15805919494338943572.a n = A199986 (n + 1)

end A199986

/-! ## A199986.P13531217593717096996

`∩[A028842(n+1), A213969(n+1)]`
-/

namespace A199986.P13531217593717096996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199986.P13531217593717096996

namespace A199986

/-- `∩[A028842(n+1), A213969(n+1)]` -/
def P13531217593717096996.Spec : Prop :=
  ∀ n, (P13531217593717096996.a n : ℤ) = A199986 (n + 1)

end A199986

/-! ## A199986.P14881430093270895617

`A007931(A099628(n+1))`
-/

namespace A199986.P14881430093270895617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007931 (A099628 (n + 1)).toNat

end

end A199986.P14881430093270895617

namespace A199986

/-- `A007931(A099628(n+1))` -/
def P14881430093270895617.Spec : Prop :=
  ∀ n, P14881430093270895617.a n = A199986 (n + 1)

end A199986

/-! ## A199986.P12108241496744495472

`∩[A007931(n+1), A028842(n+1)]`
-/

namespace A199986.P12108241496744495472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199986.P12108241496744495472

namespace A199986

/-- `∩[A007931(n+1), A028842(n+1)]` -/
def P12108241496744495472.Spec : Prop :=
  ∀ n, (P12108241496744495472.a n : ℤ) = A199986 (n + 1)

end A199986

/-!
# A199987: Numbers with digital product = 4.

The programs for A199987, there is no canonical definition to state claims against.
-/

/-! ## A199987.P1102324539446928970

`∪[A107690(n+1), A201016(n+1)]`
-/

namespace A199987.P1102324539446928970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201016 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P1102324539446928970

/-! ## A199987.P5398417550156288165

`∩[A034051(n+1), A050627(n+1)]`
-/

namespace A199987.P5398417550156288165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P5398417550156288165

/-! ## A199987.P1287850798205309543

`∩[A034051(n+1), A284323(n)]`
-/

namespace A199987.P1287850798205309543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284323 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P1287850798205309543

/-! ## A199987.P6821069483541521628

`∩[A245383(n+1), A284323(n)]`
-/

namespace A199987.P6821069483541521628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284323 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P6821069483541521628

/-! ## A199987.P3579404137535928429

`∩[A034051(n+1), A090274(n+1)]`
-/

namespace A199987.P3579404137535928429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090274 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P3579404137535928429

/-! ## A199987.P307126512557946549

`∩[A028846(n+1), A034051(n+1)]`
-/

namespace A199987.P307126512557946549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P307126512557946549

/-! ## A199987.P2836946483709486942

`∩[A028846(n+1), A245383(n+1)]`
-/

namespace A199987.P2836946483709486942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P2836946483709486942

/-! ## A199987.P158859332599485221

`A007091(eq[4, A309956(n)])`
-/

namespace A199987.P158859332599485221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199987.P158859332599485221

/-! ## A199987.P7268932061119056971

`∩[A051806(n+1), A284323(n)]`
-/

namespace A199987.P7268932061119056971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051806 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284323 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P7268932061119056971

/-! ## A199987.P1485389150036903550

`∩[A028846(n+1), A051806(n+1)]`
-/

namespace A199987.P1485389150036903550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051806 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199987.P1485389150036903550

/-!
# A199988: Numbers whose product of digits is 6.

The programs for A199988, there is no canonical definition to state claims against.
-/

/-! ## A199988.P8651980947618310816

`∪[A107692(n+1), A201055(n+1)]`
-/

namespace A199988.P8651980947618310816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107692 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P8651980947618310816

/-! ## A199988.P18348525338011439386

`∩[A245383(n+1), A276038(n+1)]`
-/

namespace A199988.P18348525338011439386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P18348525338011439386

/-! ## A199988.P484384351891114540

`∩[A034053(n+1), A245383(n+1)]`
-/

namespace A199988.P484384351891114540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034053 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P484384351891114540

/-! ## A199988.P8644168943226336939

`∩[A034053(n+1), A276038(n+1)]`
-/

namespace A199988.P8644168943226336939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034053 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P8644168943226336939

/-! ## A199988.P2859812266942747136

`∩[A089377(n+1), A276038(n+1)]`
-/

namespace A199988.P2859812266942747136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089377 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P2859812266942747136

/-! ## A199988.P1301250433883550938

`∩[A051808(n+1), A245383(n+1)]`
-/

namespace A199988.P1301250433883550938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P1301250433883550938

/-! ## A199988.P17716645600668341337

`∩[A051808(n+1), A276038(n+1)]`
-/

namespace A199988.P17716645600668341337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P17716645600668341337

/-! ## A199988.P17622983003937811872

`∩[A244607(n+1), A276038(n+1)]`
-/

namespace A199988.P17622983003937811872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244607 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199988.P17622983003937811872

/-!
# A199989: Numbers with digital product = 8.

The programs for A199989, there is no canonical definition to state claims against.
-/

/-! ## A199989.P2027762979303490117

`∪[A107694(n+1), A201056(n+1)]`
-/

namespace A199989.P2027762979303490117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P2027762979303490117

/-! ## A199989.P5380113253095076281

`∩[A028890(n+1), A034055(n+1)]`
-/

namespace A199989.P5380113253095076281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P5380113253095076281

/-! ## A199989.P7343172023949467702

`∩[A028846(n+1), A081989(n+1)]`
-/

namespace A199989.P7343172023949467702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P7343172023949467702

/-! ## A199989.P10258642892005021483

`∩[A062372(n+1), A081989(n+1)]`
-/

namespace A199989.P10258642892005021483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P10258642892005021483

/-! ## A199989.P12002541934243901341

`∩[A081989(n+1), A284324(n+1)]`
-/

namespace A199989.P12002541934243901341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284324 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P12002541934243901341

/-! ## A199989.P11821558747838182901

`∩[A028890(n+1), A051810(n+1)]`
-/

namespace A199989.P11821558747838182901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051810 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P11821558747838182901

/-! ## A199989.P13889692831211513866

`∩[A062372(n+1), A244607(n+1)]`
-/

namespace A199989.P13889692831211513866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244607 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P13889692831211513866

/-! ## A199989.P15373108830887145066

`∩[A081989(n+1), A237767(n+1)]`
-/

namespace A199989.P15373108830887145066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P15373108830887145066

/-! ## A199989.P6738491493104028503

`∩[A237767(n+1), A244607(n+1)]`
-/

namespace A199989.P6738491493104028503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237767 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244607 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P6738491493104028503

/-! ## A199989.P16187281156468682407

`∩[A244607(n+1), A284324(n+1)]`
-/

namespace A199989.P16187281156468682407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244607 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284324 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199989.P16187281156468682407

/-!
# A199990: Numbers with digital product = 10.

The programs for A199990, there is no canonical definition to state claims against.
-/

/-! ## A199990.P11641730006195559243

`∩[A245383(n+1), A328560(n+1)]`
-/

namespace A199990.P11641730006195559243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199990.P11641730006195559243

/-! ## A199990.P18178583449969919965

`∪[A107696(n+1), A201057(n+1)]`
-/

namespace A199990.P18178583449969919965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A199990.P18178583449969919965

/-! ## A199990.P12117591620883541295

`∩[A039412(n+1), A245383(n+1)]`
-/

namespace A199990.P12117591620883541295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199990.P12117591620883541295

/-! ## A199990.P8985105287637958454

`A007093(eq[10, A309958(n)])`
-/

namespace A199990.P8985105287637958454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309958 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A199990.P8985105287637958454

/-! ## A199990.P5912681662973222969

`∩[A043509(n+1), A328560(n+1)]`
-/

namespace A199990.P5912681662973222969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199990.P5912681662973222969

/-!
# A199991: Nonprime numbers whose multiplicative persistence is 1.

The programs for A199991, there is no canonical definition to state claims against.
-/

/-! ## A199991.P438011757645013408

`filter[A046510(n+1), A005171(#)]`
-/

namespace A199991.P438011757645013408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199991.P438011757645013408

/-! ## A199991.P6380887773536728552

`filter[A046510(1+n), A066247(#)]`
-/

namespace A199991.P6380887773536728552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199991.P6380887773536728552

/-! ## A199991.P9680327146727601407

`∩[A002808(n+1), A046510(n+1)]`
-/

namespace A199991.P9680327146727601407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P9680327146727601407

/-! ## A199991.P509043234296900494

`∩[A018252(n+1), A046510(n+1)]`
-/

namespace A199991.P509043234296900494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P509043234296900494

/-! ## A199991.P5967542581749960036

`∩[A046510(n+1), A141468(n+1)]`
-/

namespace A199991.P5967542581749960036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P5967542581749960036

/-! ## A199991.P9083462106854251685

`∩[A046510(n+1), A056653(n+1)]`
-/

namespace A199991.P9083462106854251685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P9083462106854251685

/-! ## A199991.P1511504422554627398

`∩[A046510(n+1), A065090(n+1)]`
-/

namespace A199991.P1511504422554627398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P1511504422554627398

/-! ## A199991.P16906291330317638115

`∩[A046510(n+1), A171581(n+1)]`
-/

namespace A199991.P16906291330317638115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P16906291330317638115

/-! ## A199991.P5302880718141346622

`∩[A046510(n+1), A173905(n+1)]`
-/

namespace A199991.P5302880718141346622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P5302880718141346622

/-! ## A199991.P18009623578657294082

`∩[A046510(n+1), A176423(n+1)]`
-/

namespace A199991.P18009623578657294082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P18009623578657294082

/-! ## A199991.P3298418701774386166

`∩[A046510(n+1), A343311(n+1)]`
-/

namespace A199991.P3298418701774386166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199991.P3298418701774386166

/-! ## A199991.P1736906866501928956

`record[A005451(A046510(n+1))]`
-/

namespace A199991.P1736906866501928956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (A046510 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199991.P1736906866501928956

/-! ## A199991.P15563351623463239708

`filter[A002808(n+1), A031346(#)]`
-/

namespace A199991.P15563351623463239708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A031346 (f1 j).toNat = 1) n)

end

end A199991.P15563351623463239708

/-! ## A199991.P17230738451906361059

`filter[A005451(n+1), A031346(#)]`
-/

namespace A199991.P17230738451906361059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A031346 (f1 j).toNat = 1) n)

end

end A199991.P17230738451906361059

/-! ## A199991.P11597183037458045568

`filter[A018252(n+1), A031346(#)]`
-/

namespace A199991.P11597183037458045568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A031346 (f1 j).toNat = 1) n)

end

end A199991.P11597183037458045568

/-! ## A199991.P15611915753196378542

`eq[1, A055671(n)+A031346(n)]`
-/

namespace A199991.P15611915753196378542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n + A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199991.P15611915753196378542

/-! ## A199991.P6843788379703127359

`eq[A055672(n)+1, A031346(n)]`
-/

namespace A199991.P6843788379703127359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199991.P6843788379703127359

/-! ## A199991.P17970103112579972551

`eq[gcd(n, A051699(n)), A031346(n)]`
-/

namespace A199991.P17970103112579972551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A051699 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199991.P17970103112579972551

/-! ## A199991.P3030968466324864507

`eq[A031346(n), A089026(A060000(n+1))]`
-/

namespace A199991.P3030968466324864507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199991.P3030968466324864507

/-!
# A199992: Composite numbers whose multiplicative persistence is 2.

The programs for A199992, there is no canonical definition to state claims against.
-/

/-! ## A199992.P14975418097625506058

`filter[A046511(n+1), A005171(#)]`
-/

namespace A199992.P14975418097625506058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199992.P14975418097625506058

/-! ## A199992.P14740346761971002307

`filter[A046511(n+1), A066247(#)]`
-/

namespace A199992.P14740346761971002307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199992.P14740346761971002307

/-! ## A199992.P13873785500212632499

`∩[A002808(1+n), A046511(n+1)]`
-/

namespace A199992.P13873785500212632499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P13873785500212632499

/-! ## A199992.P785738106758793507

`∩[A018252(n+1), A046511(n+1)]`
-/

namespace A199992.P785738106758793507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P785738106758793507

/-! ## A199992.P1089476186492979223

`∩[A046511(n+1), A141468(n+1)]`
-/

namespace A199992.P1089476186492979223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P1089476186492979223

/-! ## A199992.P10507557082229932379

`∩[A046511(n+1), A259315(n+1)]`
-/

namespace A199992.P10507557082229932379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P10507557082229932379

/-! ## A199992.P18119007283491479226

`∩[A046511(n+1), A062973(n+1)]`
-/

namespace A199992.P18119007283491479226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062973 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P18119007283491479226

/-! ## A199992.P4821112167748294036

`∩[A046511(n+1), A176423(n+1)]`
-/

namespace A199992.P4821112167748294036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P4821112167748294036

/-! ## A199992.P14000418975506322988

`∩[A046511(n+1), A056653(n+1)]`
-/

namespace A199992.P14000418975506322988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P14000418975506322988

/-! ## A199992.P7972005984916441179

`∩[A046511(n+1), A065090(n+1)]`
-/

namespace A199992.P7972005984916441179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P7972005984916441179

/-! ## A199992.P6184451865922817577

`∩[A046511(n+1), A171581(n+1)]`
-/

namespace A199992.P6184451865922817577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P6184451865922817577

/-! ## A199992.P6887321526917931150

`∩[A046511(n+1), A173905(n+1)]`
-/

namespace A199992.P6887321526917931150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199992.P6887321526917931150

/-! ## A199992.P12766442871843077793

`record[A005451(A046511(n+1))]`
-/

namespace A199992.P12766442871843077793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (A046511 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199992.P12766442871843077793

/-! ## A199992.P8757516112855136516

`eq[2, A055671(n)+A031346(n)]`
-/

namespace A199992.P8757516112855136516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n + A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199992.P8757516112855136516

/-! ## A199992.P16209215999499177632

`eq[2, A055672(n)+A031346(n)]`
-/

namespace A199992.P16209215999499177632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 n + A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199992.P16209215999499177632

/-! ## A199992.P4561002300384560608

`eq[A007918(A055672(n)), A031346(n)]`
-/

namespace A199992.P4561002300384560608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A055672 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199992.P4561002300384560608

/-! ## A199992.P3463149998001315515

`eq[A089026(A060000(n+1))+1, A031346(n)]`
-/

namespace A199992.P3463149998001315515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (A060000 (n + 1)).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199992.P3463149998001315515

/-! ## A199992.P4741451740807837122

`eq[A016789(A055671(n)/2), A031346(n)]`
-/

namespace A199992.P4741451740807837122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (SequenceMachineLib.roundAway ((A055671 n : ℚ) / 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199992.P4741451740807837122

/-! ## A199992.P6685931905595049686

`eq[A016789(A055671(n)), A031346(n)]`
-/

namespace A199992.P6685931905595049686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A055671 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A199992.P6685931905595049686

/-!
# A199993: Composite numbers whose multiplicative persistence is 3.

The programs for A199993, there is no canonical definition to state claims against.
-/

/-! ## A199993.P1555244794009386066

`filter[A046512(1+n), A005171(#)]`
-/

namespace A199993.P1555244794009386066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199993.P1555244794009386066

/-! ## A199993.P5993400663215164291

`filter[A046512(1+n), A066247(#)]`
-/

namespace A199993.P5993400663215164291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199993.P5993400663215164291

/-! ## A199993.P5363078261998195391

`∩[A002808(n+1), A046512(n+1)]`
-/

namespace A199993.P5363078261998195391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P5363078261998195391

/-! ## A199993.P11766873212565005050

`∩[A018252(n+1), A046512(n+1)]`
-/

namespace A199993.P11766873212565005050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P11766873212565005050

/-! ## A199993.P16628286140359231930

`∩[A046512(n+1), A141468(n+1)]`
-/

namespace A199993.P16628286140359231930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P16628286140359231930

/-! ## A199993.P10007078053986057885

`∩[A046512(n+1), A259315(n+1)]`
-/

namespace A199993.P10007078053986057885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P10007078053986057885

/-! ## A199993.P155982823443339650

`∩[A046512(n+1), A062973(n+1)]`
-/

namespace A199993.P155982823443339650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062973 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P155982823443339650

/-! ## A199993.P17050912805666372335

`∩[A046512(n+1), A343311(n+1)]`
-/

namespace A199993.P17050912805666372335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P17050912805666372335

/-! ## A199993.P342118840130078152

`∩[A046512(n+1), A387319(n+1)]`
-/

namespace A199993.P342118840130078152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P342118840130078152

/-! ## A199993.P12936438978249312269

`∩[A046512(n+1), A056653(n+1)]`
-/

namespace A199993.P12936438978249312269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P12936438978249312269

/-! ## A199993.P7046148504896447345

`∩[A046512(n+1), A176423(n+1)]`
-/

namespace A199993.P7046148504896447345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P7046148504896447345

/-! ## A199993.P10856593868512872131

`∩[A046512(n+1), A065090(n+1)]`
-/

namespace A199993.P10856593868512872131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P10856593868512872131

/-! ## A199993.P1062811831152973984

`∩[A046512(n+1), A171581(n+1)]`
-/

namespace A199993.P1062811831152973984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P1062811831152973984

/-! ## A199993.P9175955658390865753

`∩[A046512(n+1), A173905(n+1)]`
-/

namespace A199993.P9175955658390865753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P9175955658390865753

/-! ## A199993.P10621241170363231969

`∩[A046512(n+1), A111774(n+1)]`
-/

namespace A199993.P10621241170363231969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199993.P10621241170363231969

/-!
# A199994: Composite numbers whose multiplicative persistence is 4.

The programs for A199994, there is no canonical definition to state claims against.
-/

/-! ## A199994.P14462960083136016467

`filter[A046513(1+n), A005171(#)]`
-/

namespace A199994.P14462960083136016467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046513 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199994.P14462960083136016467

/-! ## A199994.P1729137897441617994

`filter[A046513(n+1), A066247(#)]`
-/

namespace A199994.P1729137897441617994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199994.P1729137897441617994

/-! ## A199994.P13901085930259453142

`filter[A046513(1+n), A202238(#)]`
-/

namespace A199994.P13901085930259453142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046513 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A199994.P13901085930259453142

/-! ## A199994.P6919580757113298022

`∩[A046513(n+1), A259315(n+1)]`
-/

namespace A199994.P6919580757113298022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199994.P6919580757113298022

/-! ## A199994.P3935946953647366946

`record[A005451(A046513(n+1))]`
-/

namespace A199994.P3935946953647366946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (A046513 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199994.P3935946953647366946

/-! ## A199994.P17496402426562717940

`A026239(record[A026239(A046513(n+1))])`
-/

namespace A199994.P17496402426562717940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (A046513 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A199994.P17496402426562717940

/-!
# A199995: Composite numbers whose multiplicative persistence is 5.

The programs for A199995, there is no canonical definition to state claims against.
-/

/-! ## A199995.P16088788525243691214

`filter[A046514(1+n), A005171(#)]`
-/

namespace A199995.P16088788525243691214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046514 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199995.P16088788525243691214

/-! ## A199995.P7743480936717755191

`filter[A046514(1+n), A066247(#)]`
-/

namespace A199995.P7743480936717755191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046514 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199995.P7743480936717755191

/-! ## A199995.P12591136162414600169

`filter[A046514(1+n), A202238(#)]`
-/

namespace A199995.P12591136162414600169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046514 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A199995.P12591136162414600169

/-! ## A199995.P8873448852340173022

`record[A005451(A046514(n+1))]`
-/

namespace A199995.P8873448852340173022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (A046514 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199995.P8873448852340173022

/-! ## A199995.P4512381128020662588

`filter[A046514(n+1), A143731(#)]`
-/

namespace A199995.P4512381128020662588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A199995.P4512381128020662588

/-! ## A199995.P18172245111198767264

`filter[A046514(n+1), A395053(#)]`
-/

namespace A199995.P18172245111198767264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A395053 (f1 j).toNat = 1) n)

end

end A199995.P18172245111198767264

/-!
# A199996: Composite numbers whose multiplicative persistence is 6.

The programs for A199996, there is no canonical definition to state claims against.
-/

/-! ## A199996.P12594911049137172704

`filter[A046515(n+1), A066247(A000005(#))]`
-/

namespace A199996.P12594911049137172704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (A000005 (f1 j).toNat).toNat = 1) n)

end

end A199996.P12594911049137172704

/-! ## A199996.P106961542659055975

`filter[A046515(n+1), A005171(#)]`
-/

namespace A199996.P106961542659055975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A199996.P106961542659055975

/-! ## A199996.P9036559623502866844

`filter[A046515(n+1), A066247(#)]`
-/

namespace A199996.P9036559623502866844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A199996.P9036559623502866844

/-! ## A199996.P610993215287762973

`filter[A046515(n+1), A202238(#)]`
-/

namespace A199996.P610993215287762973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A199996.P610993215287762973

/-! ## A199996.P882013543531983219

`filter[A046515(n+1), A174898(#)]`
-/

namespace A199996.P882013543531983219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174898 (f1 j).toNat = 1) n)

end

end A199996.P882013543531983219

/-!
# A199997: Composite numbers whose multiplicative persistence is 7.

The programs for A199997, there is no canonical definition to state claims against.
-/

/-! ## A199997.P3607144362264492546

`A046516(A246091(n+1)%A059801(n+1))`
-/

namespace A199997.P3607144362264492546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046516 (Int.tmod (A246091 (n + 1)) (A059801 (n + 1))).toNat

end

end A199997.P3607144362264492546

/-!
# A199998: Composite numbers whose multiplicative persistence is 8.

The programs for A199998, there is no canonical definition to state claims against.
-/

/-! ## A199998.P8204338933150036406

`record[gcd(A027190(n+1), A046517(n+1))]`
-/

namespace A199998.P8204338933150036406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027190 (n + 1)) (A046517 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199998.P8204338933150036406

/-! ## A199998.P4464403625690241906

`A046517(∑[A348029(n+1)!])`
-/

namespace A199998.P4464403625690241906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A348029 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046517 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199998.P4464403625690241906

/-!
# A199999: Composite numbers whose multiplicative persistence is 9.

The programs for A199999, there is no canonical definition to state claims against.
-/

/-! ## A199999.P2386524204324610907

`A046518(A062399(n)+A004218(n+4))`
-/

namespace A199999.P2386524204324610907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046518 (A062399 n + A004218 (n + 4)).toNat

end

end A199999.P2386524204324610907

/-! ## A199999.P14099845207134834233

`record[A046518(A124010(3*n+5))]`
-/

namespace A199999.P14099845207134834233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046518 (A124010 (3 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199999.P14099845207134834233

