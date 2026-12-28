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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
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
import Tactics.Generated.induction_first_order
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_norm_num
import Tactics.Generated.unfold_ring
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A182800: Positions of composites in A167171.

The programs for A182800, the canonical program `A182800.P6844681873774736261` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182800 has offset 1).

The definition of A182800 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182800.P2260981765975716809

`comp[A182799(1+n)-1]+1`
-/

namespace A182800.P2260981765975716809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182799 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A182800.P2260981765975716809

namespace A182800

/-- `comp[A182799(1+n)-1]+1` -/
def P2260981765975716809.Spec : Prop :=
  ∀ n, (P2260981765975716809.a n : ℤ) = A182800 (n + 1)

end A182800

/-! ## A182800.P6844681873774736261

`A000720(A006881(1+n))+n+1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A182800

/-- `A000720(A006881(1+n))+n+1` -/
def P6844681873774736261.Spec : Prop :=
  ∀ n, P6844681873774736261.a n = A182800 (n + 1)

theorem P6844681873774736261.correct : P6844681873774736261.Spec := by
  intro n
  simp only [A182800, Nat.add_sub_cancel]

end A182800

/-! ## A182800.P14335306611582508878

`A000720(eq[4, A077462(n)])+1+n`
-/

namespace A182800.P14335306611582508878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1 + (n : ℤ)

end

end A182800.P14335306611582508878

namespace A182800

/-- `A000720(eq[4, A077462(n)])+1+n` -/
def P14335306611582508878.Spec : Prop :=
  ∀ n, P14335306611582508878.a n = A182800 (n + 1)

end A182800

/-! ## A182800.P2121751149940648754

`eq[0, A010051(A167171(n+1))]+1`
-/

namespace A182800.P2121751149940648754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A167171 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182800.P2121751149940648754

namespace A182800

/-- `eq[0, A010051(A167171(n+1))]+1` -/
def P2121751149940648754.Spec : Prop :=
  ∀ n, (P2121751149940648754.a n : ℤ) = A182800 (n + 1)

end A182800

/-! ## A182800.P16159184771153902398

`eq[4, A000005(A167171(abs(1-n)+1))]`
-/

namespace A182800.P16159184771153902398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A167171 (|1 - (n : ℤ)| + 1).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182800.P16159184771153902398

namespace A182800

/-- `eq[4, A000005(A167171(abs(1-n)+1))]` -/
def P16159184771153902398.Spec : Prop :=
  ∀ n, (P16159184771153902398.a n : ℤ) = A182800 (n + 1)

end A182800

/-! ## A182800.P17188382179158213293

`A036234(A006881(n+1))+n`
-/

namespace A182800.P17188382179158213293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A006881 (n + 1)).toNat + (n : ℤ)

end

end A182800.P17188382179158213293

namespace A182800

/-- `A036234(A006881(n+1))+n` -/
def P17188382179158213293.Spec : Prop :=
  ∀ n, P17188382179158213293.a n = A182800 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17188382179158213293.correct : P17188382179158213293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A182800] [A182800.P17188382179158213293.a, A182800.P6844681873774736261.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006881, A006881.P9546401734316253315.f1, A006881.P9546401734316253315.f2, A006881.P9546401734316253315.a, A036234, A036234.P2906282677021386800.a, A051709, A051709.P8066883811744733228.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a]

end A182800

/-! ## A182800.P13898786123537382335

`A000720(eq[2, A066882(n)])+1+n`
-/

namespace A182800.P13898786123537382335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1 + (n : ℤ)

end

end A182800.P13898786123537382335

namespace A182800

/-- `A000720(eq[2, A066882(n)])+1+n` -/
def P13898786123537382335.Spec : Prop :=
  ∀ n, P13898786123537382335.a n = A182800 (n + 1)

end A182800

/-! ## A182800.P1229604625993965910

`A000720(eq[3, A002033(n)])+n+1`
-/

namespace A182800.P1229604625993965910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + (n + 1 : ℤ)

end

end A182800.P1229604625993965910

namespace A182800

/-- `A000720(eq[3, A002033(n)])+n+1` -/
def P1229604625993965910.Spec : Prop :=
  ∀ n, P1229604625993965910.a n = A182800 (n + 1)

end A182800

/-! ## A182800.P3649240187612102606

`A036234(eq[A008683(n+1)+1, A001222(n+1)]+1)+n`
-/

namespace A182800.P3649240187612102606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1) + (n : ℤ)

end

end A182800.P3649240187612102606

namespace A182800

/-- `A036234(eq[A008683(n+1)+1, A001222(n+1)]+1)+n` -/
def P3649240187612102606.Spec : Prop :=
  ∀ n, P3649240187612102606.a n = A182800 (n + 1)

end A182800

/-!
# A182801: Joint-rank array of the numbers j*r^(i-1), where r = golden ratio = (1+sqrt(5))/2, i>=1, j>=1, read by antidiagonals.

The programs for A182801, there is no canonical definition to state claims against.
-/

/-! ## A182801.P4379795467069357376

`A054710(2^A385436(n+1))`
-/

namespace A182801.P4379795467069357376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054710 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A385436 (n + 1) : ℤ))).toNat

end

end A182801.P4379795467069357376

/-! ## A182801.P7471729799647104650

`A385429(2^A385436(n+1))`
-/

namespace A182801.P7471729799647104650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385429 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A385436 (n + 1) : ℤ))).toNat

end

end A182801.P7471729799647104650

/-! ## A182801.P16019848408569328597

`A385436(n+1)%A270677(2^n-1)+1`
-/

namespace A182801.P16019848408569328597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A385436 (n + 1)) (A270677 (2 ^ n - 1)) + 1

end

end A182801.P16019848408569328597

/-! ## A182801.P15714619641644828617

`A385436(n+1)+A010136(A022188(n))`
-/

namespace A182801.P15714619641644828617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385436 (n + 1) + A010136 (A022188 n).toNat

end

end A182801.P15714619641644828617

/-! ## A182801.P5537017162709357410

`A385436(n+1)+A054977(A006356(n))`
-/

namespace A182801.P5537017162709357410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385436 (n + 1) + A054977 (A006356 n).toNat

end

end A182801.P5537017162709357410

/-!
# A182803: Number of 8-core partitions of n.

The programs for A182803, there is no canonical definition to state claims against.
-/

/-! ## A182803.P6413951097421936317

`A175595(A155212(n+5)-1)`
-/

namespace A182803.P6413951097421936317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175595 (A155212 (n + 5) - 1).toNat

end

end A182803.P6413951097421936317

/-!
# A182804: Number of 9-core partitions of n.

The programs for A182804, there is no canonical definition to state claims against.
-/

/-! ## A182804.P17737310953622593649

`A175595(A056000(6+n))`
-/

namespace A182804.P17737310953622593649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175595 (A056000 (6 + n)).toNat

end

end A182804.P17737310953622593649

/-!
# A182805: Number of 10-core partitions of n.

The programs for A182805, there is no canonical definition to state claims against.
-/

/-! ## A182805.P3968332601503225158

`A175595(A000217(n+11)-11)`
-/

namespace A182805.P3968332601503225158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175595 (A000217 (n + 11) - 11).toNat

end

end A182805.P3968332601503225158

/-! ## A182805.P15806657107490572342

`A175595(eq[10, A025581(n)])`
-/

namespace A182805.P15806657107490572342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175595 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182805.P15806657107490572342

/-!
# A182806: Number of partitions of 3n into parts >= 3.

The programs for A182806, there is no canonical definition to state claims against.
-/

/-! ## A182806.P8291871482106724134

`A008483(3*n)`
-/

namespace A182806.P8291871482106724134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (3 * n)

end

end A182806.P8291871482106724134

/-! ## A182806.P5261791988827696473

`∑[A008484(3*n)]`
-/

namespace A182806.P5261791988827696473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008484 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182806.P5261791988827696473

/-! ## A182806.P1324305856796705439

`A026796(3*(1+n))`
-/

namespace A182806.P1324305856796705439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (3 * (1 + n))

end

end A182806.P1324305856796705439

/-! ## A182806.P4540394628135149746

`A165652(3*n)+1`
-/

namespace A182806.P4540394628135149746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165652 (3 * n) + 1

end

end A182806.P4540394628135149746

/-! ## A182806.P7386634826992365303

`∑[A026797(3*n+4)]`
-/

namespace A182806.P7386634826992365303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026797 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182806.P7386634826992365303

/-!
# A182807: Number of partitions of 3n+1 into parts >= 3.

The programs for A182807, there is no canonical definition to state claims against.
-/

/-! ## A182807.P7796679192788195132

`A008483(3*n+1)`
-/

namespace A182807.P7796679192788195132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (3 * n + 1)

end

end A182807.P7796679192788195132

/-! ## A182807.P13275163542323668729

`A026796(3*n+4)`
-/

namespace A182807.P13275163542323668729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (3 * n + 4)

end

end A182807.P13275163542323668729

/-! ## A182807.P16778117981103534526

`∑[A008484(1+3*n)]`
-/

namespace A182807.P16778117981103534526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008484 (1 + 3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182807.P16778117981103534526

/-! ## A182807.P12663784425434205537

`∑[A026797(3*n+5)]`
-/

namespace A182807.P12663784425434205537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026797 (3 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182807.P12663784425434205537

/-! ## A182807.P7362111542235107822

`∑[A185224(3*n+1)]+n`
-/

namespace A182807.P7362111542235107822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185224 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A182807.P7362111542235107822

/-! ## A182807.P2799720437593594477

`record[A008483(Δ[A093005(n+1)])]`
-/

namespace A182807.P2799720437593594477
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182807.P2799720437593594477

/-! ## A182807.P170255967305709865

`A165652(3*n+1)+A000035(A069690(n+1))`
-/

namespace A182807.P170255967305709865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165652 (3 * n + 1) + A000035 (A069690 (n + 1)).toNat

end

end A182807.P170255967305709865

/-!
# A182808: Number of partitions of 3n + 2 into parts >= 3.

The programs for A182808, there is no canonical definition to state claims against.
-/

/-! ## A182808.P6810447302025077274

`A008483(3*n+2)`
-/

namespace A182808.P6810447302025077274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (3 * n + 2)

end

end A182808.P6810447302025077274

/-! ## A182808.P7879906563585574387

`A026796(3*n+5)`
-/

namespace A182808.P7879906563585574387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (3 * n + 5)

end

end A182808.P7879906563585574387

/-! ## A182808.P2334909714648477605

`∑[A008484(2+n*3)]`
-/

namespace A182808.P2334909714648477605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008484 (2 + n * 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182808.P2334909714648477605

/-! ## A182808.P10867987516157214053

`∑[A026797(3*(n+2))]`
-/

namespace A182808.P10867987516157214053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026797 (3 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182808.P10867987516157214053

/-! ## A182808.P14988229246484591407

`∑[A185224(3*n+2)]+n`
-/

namespace A182808.P14988229246484591407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185224 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A182808.P14988229246484591407

/-! ## A182808.P15501669690893762579

`A165652(3*n+2)+A048993(floor(1/(n+1)))`
-/

namespace A182808.P15501669690893762579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165652 (3 * n + 2) + A048993 ⌊1 / (n + 1 : ℚ)⌋.toNat

end

end A182808.P15501669690893762579

/-! ## A182808.P2101865624966241546

`A254651(A000040(n+1))+A165652(3*n+2)`
-/

namespace A182808.P2101865624966241546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254651 (A000040 (n + 1)).toNat + A165652 (3 * n + 2)

end

end A182808.P2101865624966241546

/-! ## A182808.P1561271308816130688

`A002865(A080030(3*n))-A002865(3*n)`
-/

namespace A182808.P1561271308816130688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (A080030 (3 * n)).toNat - A002865 (3 * n)

end

end A182808.P1561271308816130688

/-!
# A182810: Array read by antidiagonals which lists the partition number of the numbers of the table A182630.

The programs for A182810, there is no canonical definition to state claims against.
-/

/-! ## A182810.P3659091784617549629

`A000041(A182630(n))`
-/

namespace A182810.P3659091784617549629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A182630 n).toNat

end

end A182810.P3659091784617549629

/-! ## A182810.P6367106454228322394

`A035363(2*A182630(n))`
-/

namespace A182810.P6367106454228322394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * A182630 n).toNat

end

end A182810.P6367106454228322394

/-! ## A182810.P10448175829325522407

`A100824(2*A182630(n))`
-/

namespace A182810.P10448175829325522407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100824 (2 * A182630 n).toNat

end

end A182810.P10448175829325522407

/-! ## A182810.P13338393325674092725

`A035377(3*A182630(n))`
-/

namespace A182810.P13338393325674092725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 (3 * A182630 n).toNat

end

end A182810.P13338393325674092725

/-! ## A182810.P13671743711787057569

`A035444(4*A182630(n))`
-/

namespace A182810.P13671743711787057569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 (4 * A182630 n).toNat

end

end A182810.P13671743711787057569

/-! ## A182810.P3081836129338988054

`A213598(A182630(A118759(n)))`
-/

namespace A182810.P3081836129338988054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 (A182630 (A118759 n).toNat).toNat

end

end A182810.P3081836129338988054

/-!
# A182814: Main diagonal of table A182630.

The programs for A182814, the canonical program `A182814.P4797299021367374248` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182814 has offset 0).

The definition of A182814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182814.P4797299021367374248

`A182630(C(n+n+1, 2)+n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A182814

/-- `A182630(C(n+n+1, 2)+n)` -/
def P4797299021367374248.Spec : Prop :=
  ∀ n, P4797299021367374248.a n = A182814 n

theorem P4797299021367374248.correct : P4797299021367374248.Spec := by
  intro n
  simp only [A182814]

end A182814

/-! ## A182814.P15472455196561210460

`n*∑[char[∑[n]]]+col(n)`
-/

namespace A182814.P15472455196561210460
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j) + SequenceMachineLib.triCol n

end

end A182814.P15472455196561210460

namespace A182814

/-- `n*∑[char[∑[n]]]+col(n)` -/
def P15472455196561210460.Spec : Prop :=
  ∀ n, (P15472455196561210460.a n : ℤ) = A182814 n

end A182814

/-! ## A182814.P14643691946839439176

`col(n)+(1+row(n))*n`
-/

namespace A182814.P14643691946839439176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + (1 + SequenceMachineLib.triRow n) * n

end

end A182814.P14643691946839439176

namespace A182814

/-- `col(n)+(1+row(n))*n` -/
def P14643691946839439176.Spec : Prop :=
  ∀ n, (P14643691946839439176.a n : ℤ) = A182814 n

end A182814

/-! ## A182814.P6974532037459511334

`col(n)+∑[abs(T(n-1,k))]*n` with `a(0)=1`
-/

namespace A182814.P6974532037459511334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + (∑ j ∈ Finset.range (n + 1), f1 j) * n

end

end A182814.P6974532037459511334

namespace A182814

/-- `col(n)+∑[abs(T(n-1,k))]*n` -/
def P6974532037459511334.Spec : Prop :=
  ∀ n, (P6974532037459511334.a n : ℤ) = A182814 n

end A182814

/-! ## A182814.P6478095985894040737

`col(n)-xor(row(n), -1)*n`
-/

namespace A182814.P6478095985894040737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - Int.xor (SequenceMachineLib.triRow n : ℤ) (-1) * (n : ℤ)

end

end A182814.P6478095985894040737

namespace A182814

/-- `col(n)-xor(row(n), -1)*n` -/
def P6478095985894040737.Spec : Prop :=
  ∀ n, P6478095985894040737.a n = A182814 n

end A182814

/-! ## A182814.P10157834541432401626

`A380548(n+1)-1`
-/

namespace A182814.P10157834541432401626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380548 (n + 1) - 1

end

end A182814.P10157834541432401626

namespace A182814

/-- `A380548(n+1)-1` -/
def P10157834541432401626.Spec : Prop :=
  ∀ n, P10157834541432401626.a n = A182814 n

end A182814

/-! ## A182814.P6910053366989321813

`col(n)+n*∑[A010054(n)]`
-/

namespace A182814.P6910053366989321813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) + (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182814.P6910053366989321813

namespace A182814

/-- `col(n)+n*∑[A010054(n)]` -/
def P6910053366989321813.Spec : Prop :=
  ∀ n, P6910053366989321813.a n = A182814 n

end A182814

/-! ## A182814.P17602019113576772795

`∑[n]+n-C(A083920(n), 2)`
-/

namespace A182814.P17602019113576772795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ((n : ℤ) - (Nat.choose (A083920 n).toNat 2 : ℤ))

end

end A182814.P17602019113576772795

namespace A182814

/-- `∑[n]+n-C(A083920(n), 2)` -/
def P17602019113576772795.Spec : Prop :=
  ∀ n, P17602019113576772795.a n = A182814 n

end A182814

/-! ## A182814.P2685927134900274770

`A002262(n)+n*∑[char[∑[n]]]`
-/

namespace A182814.P2685927134900274770
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n + ((n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)

end

end A182814.P2685927134900274770

namespace A182814

/-- `A002262(n)+n*∑[char[∑[n]]]` -/
def P2685927134900274770.Spec : Prop :=
  ∀ n, P2685927134900274770.a n = A182814 n

end A182814

/-! ## A182814.P16437351882406567468

`n*(comp[∑[n]]-n)-A057944(n)`
-/

namespace A182814.P16437351882406567468
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) - A057944 n

end

end A182814.P16437351882406567468

namespace A182814

/-- `n*(comp[∑[n]]-n)-A057944(n)` -/
def P16437351882406567468.Spec : Prop :=
  ∀ n, P16437351882406567468.a n = A182814 n

end A182814

/-! ## A182814.P14209763271134393620

`A023443(A380548(n+1))`
-/

namespace A182814.P14209763271134393620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A380548 (n + 1)).toNat

end

end A182814.P14209763271134393620

namespace A182814

/-- `A023443(A380548(n+1))` -/
def P14209763271134393620.Spec : Prop :=
  ∀ n, P14209763271134393620.a n = A182814 n

end A182814

/-!
# A182815: The third row of table A182630.

The programs for A182815, there is no canonical definition to state claims against.
-/

/-! ## A182815.P12836353873779775760

`col(n)+∑[abs(T(n-1,k))]` with `a(0)=2`
-/

namespace A182815.P12836353873779775760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182815.P12836353873779775760

/-! ## A182815.P12042260465319517634

`∑[floor(T(n-1,k))]+col(n)` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A182815.P12042260465319517634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.triCol n

end

end A182815.P12042260465319517634

/-! ## A182815.P15003461671859049120

`comp[∑[n]]-C(row(n), 2)`
-/

namespace A182815.P15003461671859049120
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n) 2 : ℤ)

end

end A182815.P15003461671859049120

/-! ## A182815.P1630583451734963199

`∑[T(n-1,k)+T(n-1,k+1)]+col(n)` with `a(0)=2`
-/

namespace A182815.P1630583451734963199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpRight f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.triCol n

end

end A182815.P1630583451734963199

/-! ## A182815.P11952446971537089622

`col(n)-∑[round(T(n-1,k))]` with `a(0)=-2, a(1)=-2`

`round` is left out, it is the identity on integers.
-/

namespace A182815.P11952446971537089622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2, -2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182815.P11952446971537089622

/-! ## A182815.P3102496937013833993

`∑[2*char[∑[n]]]+col(n)`
-/

namespace A182815.P3102496937013833993
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.triCol n

end

end A182815.P3102496937013833993

/-! ## A182815.P3206178332188059692

`col(n)+2*(row(n)+1)`
-/

namespace A182815.P3206178332188059692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 2 * (SequenceMachineLib.triRow n + 1)

end

end A182815.P3206178332188059692

/-! ## A182815.P7821556515019784145

`2+row(n)+col(n)+row(n)`
-/

namespace A182815.P7821556515019784145
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n) + SequenceMachineLib.triRow n

end

end A182815.P7821556515019784145

/-! ## A182815.P3501758894170578607

`comp[∑[n]]+n-eq[0, floor(2*sqrt(n))%2]`
-/

namespace A182815.P3501758894170578607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt (n : ℝ)⌋ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n : ℤ) - (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n : ℤ)

end

end A182815.P3501758894170578607

/-! ## A182815.P2258255577548789882

`∑[2*char[∑[n]]]+n-C(∑[char[∑[n]]], 2)`
-/

namespace A182815.P2258255577548789882
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ))

end

end A182815.P2258255577548789882

/-!
# A182816: Number of values b in Z/nZ such that b^n = b.

The programs for A182816, the canonical program `A182816.P15538426458893494896` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182816 has offset 1).

The definition of A182816 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182816.P15538426458893494896

`∏{p}[n+1, gcd(n, A000010(#))+1]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A182816

/-- `∏{p}[n+1, gcd(n, A000010(#))+1]` -/
def P15538426458893494896.Spec : Prop :=
  ∀ n, (P15538426458893494896.a n : ℤ) = A182816 (n + 1)

theorem P15538426458893494896.correct : P15538426458893494896.Spec := by
  intro n
  simp only [A182816, Nat.add_sub_cancel]

end A182816

/-! ## A182816.P16885907594049596984

`A337632(∑[n+1]-A002322(n+1)+1)`
-/

namespace A182816.P16885907594049596984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337632 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A002322 (n + 1) + 1).toNat

end

end A182816.P16885907594049596984

namespace A182816

/-- `A337632(∑[n+1]-A002322(n+1)+1)` -/
def P16885907594049596984.Spec : Prop :=
  ∀ n, P16885907594049596984.a n = A182816 (n + 1)

end A182816

/-! ## A182816.P4490608739021250346

`A367580(A053149(n+1))`
-/

namespace A182816.P4490608739021250346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367580 (A053149 (n + 1)).toNat

end

end A182816.P4490608739021250346

namespace A182816

/-- `A367580(A053149(n+1))` -/
def P4490608739021250346.Spec : Prop :=
  ∀ n, P4490608739021250346.a n = A182816 (n + 1)

end A182816

/-! ## A182816.P6069028006977747832

`A195637(A220416(n+1))`
-/

namespace A182816.P6069028006977747832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195637 (A220416 (n + 1)).toNat

end

end A182816.P6069028006977747832

namespace A182816

/-- `A195637(A220416(n+1))` -/
def P6069028006977747832.Spec : Prop :=
  ∀ n, P6069028006977747832.a n = A182816 (n + 1)

end A182816

/-! ## A182816.P11549358345821208153

`A375240(A223925(n+1))`
-/

namespace A182816.P11549358345821208153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375240 (A223925 (n + 1)).toNat

end

end A182816.P11549358345821208153

namespace A182816

/-- `A375240(A223925(n+1))` -/
def P11549358345821208153.Spec : Prop :=
  ∀ n, P11549358345821208153.a n = A182816 (n + 1)

end A182816

/-!
# A182817: Number of elements k in Z/mZ such that k^m=k, for nonprime m = A018252(n).

The programs for A182817, the canonical program `A182817.P14309563797210267358` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182817 has offset 1).

The definition of A182817 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A182816, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A182817.P14309563797210267358

`A182816(A018252(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A182817

/-- `A182816(A018252(n+1))` -/
def P14309563797210267358.Spec : Prop :=
  ∀ n, P14309563797210267358.a n = A182817 (n + 1)

theorem P14309563797210267358.correct : P14309563797210267358.Spec := by
  intro n
  simp only [A182817, Nat.add_sub_cancel]

end A182817

/-!
# A182818: G.f.: exp( Sum_{n>=1} sigma(2n)*x^n/n ).

The programs for A182818, there is no canonical definition to state claims against.
-/

/-! ## A182818.P8868160151197998183

`∑[A398096(n)]`
-/

namespace A182818.P8868160151197998183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182818.P8868160151197998183

/-! ## A182818.P16172697456661793052

`∑[A398074(∑[n+3])]`
-/

namespace A182818.P16172697456661793052
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398074 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182818.P16172697456661793052

/-! ## A182818.P2303194328529499140

`∑[record[A144558(A261697(n+1))]]`
-/

namespace A182818.P2303194328529499140
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144558 (A261697 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182818.P2303194328529499140

/-! ## A182818.P3947359551018031411

`∑[A091357(n+3)-A036638(A036632(n))]`
-/

namespace A182818.P3947359551018031411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091357 (n + 3) - A036638 (A036632 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182818.P3947359551018031411

/-! ## A182818.P14455300377976512247

`∑[A123577(A002572(n+1))+A000041(2*n)]`
-/

namespace A182818.P14455300377976512247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123577 (A002572 (n + 1)).toNat + A000041 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182818.P14455300377976512247

/-!
# A182819: G.f.: exp( Sum_{n>=1} sigma(3n)*x^n/n ).

The programs for A182819, there is no canonical definition to state claims against.
-/

/-! ## A182819.P3974289882692956878

`record[A286953(n)-A185037(n)]`
-/

namespace A182819.P3974289882692956878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286953 n - A185037 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182819.P3974289882692956878

/-!
# A182820: G.f.: exp( Sum_{n>=1} sigma(4n)*x^n/n ).

The programs for A182820, there is no canonical definition to state claims against.
-/

/-! ## A182820.P17979836042346867128

`A001794(n)-A033103(A386455(n))`
-/

namespace A182820.P17979836042346867128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001794 n - A033103 (A386455 n).toNat

end

end A182820.P17979836042346867128

/-!
# A182821: Expansion of g.f.: exp( Sum_{n>=1} sigma(5*n)*x^n/n ).

The programs for A182821, there is no canonical definition to state claims against.
-/

/-! ## A182821.P10910664911278651716

`A213260(n)-A008574(A121591(n+1))`
-/

namespace A182821.P10910664911278651716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213260 n - A008574 (A121591 (n + 1)).toNat

end

end A182821.P10910664911278651716

/-! ## A182821.P17016464506450823866

`A222250(A213260(n))/5`
-/

namespace A182821.P17016464506450823866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222250 (A213260 n).toNat : ℚ) / 5

end

end A182821.P17016464506450823866

/-!
# A182822: Exponential Riordan array, defining orthogonal polynomials related to permutations without double falls.

The programs for A182822, the canonical program `A182822.P8549289063846872684` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182822 has offset 0).

The definition of A182822 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182822.P8549289063846872684

`T(n-1,k-1)+(col(n)+1)*T(n-1,k)+(col(n)+1)²*T(n-1,k+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182822

/-- `T(n-1,k-1)+(col(n)+1)*T(n-1,k)+(col(n)+1)²*T(n-1,k+1)` -/
def P8549289063846872684.Spec : Prop :=
  ∀ n, (P8549289063846872684.a n : ℤ) = A182822 n

theorem P8549289063846872684.correct : P8549289063846872684.Spec := by
  intro n
  simp only [A182822]

end A182822

/-!
# A182825: E.g.f. 1/(cos(sqrt(3)*x) - sin(sqrt(3)*x)/sqrt(3)).

The programs for A182825, there is no canonical definition to state claims against.
-/

/-! ## A182825.P637106817615980105

`A000265(A014551(n))*A080635(n)`
-/

namespace A182825.P637106817615980105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A014551 n).toNat * A080635 n

end

end A182825.P637106817615980105

/-! ## A182825.P3504194738102671533

`A182824(∑[n])`
-/

namespace A182825.P3504194738102671533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182824 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182825.P3504194738102671533

/-!
# A182827: E.g.f. 1/sqrt(1+2x+4x^2).

The programs for A182827, there is no canonical definition to state claims against.
-/

/-! ## A182827.P17956170467033910731

`n!/A116092(n)*A012000(n)²`
-/

namespace A182827.P17956170467033910731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (A116092 n : ℚ) * (A012000 n ^ 2 : ℚ)

end

end A182827.P17956170467033910731

/-! ## A182827.P5644623324155278669

`A182826(∑[n])`
-/

namespace A182827.P5644623324155278669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182826 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182827.P5644623324155278669

/-!
# A182828: Array of the numbers (3*i+1)*3^j, i>=0, j>=0, read by antidiagonals.

The programs for A182828, the canonical program `A182828.P17855746952642674139` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182828 has offset 1).

The definition of A182828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182828.P17855746952642674139

`(3*col(n)+1)*3^(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182828

/-- `(3*col(n)+1)*3^(row(n)-col(n))` -/
def P17855746952642674139.Spec : Prop :=
  ∀ n, P17855746952642674139.a n = (A182828 (n + 1) : ℚ)

end A182828

/-! ## A182828.P8212806809275770378

`3^(row(n)-col(n))*A016777(col(n))`
-/

namespace A182828.P8212806809275770378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A016777 (SequenceMachineLib.triCol n) : ℚ)

end

end A182828.P8212806809275770378

namespace A182828

/-- `3^(row(n)-col(n))*A016777(col(n))` -/
def P8212806809275770378.Spec : Prop :=
  ∀ n, P8212806809275770378.a n = (A182828 (n + 1) : ℚ)

end A182828

/-! ## A182828.P9119580815935160790

`A182830(n+1)-A140303(n)`
-/

namespace A182828.P9119580815935160790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182830 (n + 1) - A140303 n

end

end A182828.P9119580815935160790

namespace A182828

/-- `A182830(n+1)-A140303(n)` -/
def P9119580815935160790.Spec : Prop :=
  ∀ n, P9119580815935160790.a n = A182828 (n + 1)

end A182828

/-! ## A182828.P15134771102316213058

`A016777(A002262(n))*A140303(n)`
-/

namespace A182828.P15134771102316213058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A002262 n).toNat * A140303 n

end

end A182828.P15134771102316213058

namespace A182828

/-- `A016777(A002262(n))*A140303(n)` -/
def P15134771102316213058.Spec : Prop :=
  ∀ n, P15134771102316213058.a n = A182828 (n + 1)

end A182828

/-! ## A182828.P11543583242393765094

`A016777(log2(A059268(n)))*A140303(n)`
-/

namespace A182828.P11543583242393765094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ))).toNat * A140303 n

end

end A182828.P11543583242393765094

namespace A182828

/-- `A016777(log2(A059268(n)))*A140303(n)` -/
def P11543583242393765094.Spec : Prop :=
  ∀ n, P11543583242393765094.a n = A182828 (n + 1)

end A182828

/-! ## A182828.P17974808890065551116

`A026178(A158405(n+1))*A140303(n)`
-/

namespace A182828.P17974808890065551116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026178 (A158405 (n + 1)).toNat * A140303 n

end

end A182828.P17974808890065551116

namespace A182828

/-- `A026178(A158405(n+1))*A140303(n)` -/
def P17974808890065551116.Spec : Prop :=
  ∀ n, P17974808890065551116.a n = A182828 (n + 1)

end A182828

/-! ## A182828.P13983243326032778786

`A000244(A025581(n))*A016777(A002262(n))`
-/

namespace A182828.P13983243326032778786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A025581 n).toNat * A016777 (A002262 n).toNat

end

end A182828.P13983243326032778786

namespace A182828

/-- `A000244(A025581(n))*A016777(A002262(n))` -/
def P13983243326032778786.Spec : Prop :=
  ∀ n, P13983243326032778786.a n = A182828 (n + 1)

end A182828

/-! ## A182828.P318916273129878376

`A048785(A059268(n))*A140303(n)`
-/

namespace A182828.P318916273129878376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (A059268 n).toNat * A140303 n

end

end A182828.P318916273129878376

namespace A182828

/-- `A048785(A059268(n))*A140303(n)` -/
def P318916273129878376.Spec : Prop :=
  ∀ n, P318916273129878376.a n = A182828 (n + 1)

end A182828

/-! ## A182828.P7033042795477453133

`A036288(A140303(A061579(n)))*A140303(n)`
-/

namespace A182828.P7033042795477453133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (A140303 (A061579 n).toNat).toNat * A140303 n

end

end A182828.P7033042795477453133

namespace A182828

/-- `A036288(A140303(A061579(n)))*A140303(n)` -/
def P7033042795477453133.Spec : Prop :=
  ∀ n, P7033042795477453133.a n = A182828 (n + 1)

end A182828

/-!
# A182830: Array of the numbers (3*i+2)*3^j, i>=0, j>=0, read by antidiagonals.

The programs for A182830, the canonical program `A182830.P3917045432215848973` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182830 has offset 1).

The definition of A182830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182830.P3917045432215848973

`(3*col(n)+2)*3^(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182830

/-- `(3*col(n)+2)*3^(row(n)-col(n))` -/
def P3917045432215848973.Spec : Prop :=
  ∀ n, P3917045432215848973.a n = (A182830 (n + 1) : ℚ)

end A182830

/-! ## A182830.P15542722547412677108

`A182828(1+n)+A140303(n)`
-/

namespace A182830.P15542722547412677108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182828 (1 + n) + A140303 n

end

end A182830.P15542722547412677108

namespace A182830

/-- `A182828(1+n)+A140303(n)` -/
def P15542722547412677108.Spec : Prop :=
  ∀ n, P15542722547412677108.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P15623099858748983177

`A016789(A002262(n))*A140303(n)`
-/

namespace A182830.P15623099858748983177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A002262 n).toNat * A140303 n

end

end A182830.P15623099858748983177

namespace A182830

/-- `A016789(A002262(n))*A140303(n)` -/
def P15623099858748983177.Spec : Prop :=
  ∀ n, P15623099858748983177.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P8250864291613245381

`A182828(n+1)+A000244(A025581(n))`
-/

namespace A182830.P8250864291613245381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182828 (n + 1) + A000244 (A025581 n).toNat

end

end A182830.P8250864291613245381

namespace A182830

/-- `A182828(n+1)+A000244(A025581(n))` -/
def P8250864291613245381.Spec : Prop :=
  ∀ n, P8250864291613245381.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P7639431227046851292

`A182828(n+1)+A108411(A099375(n))`
-/

namespace A182830.P7639431227046851292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182828 (n + 1) + A108411 (A099375 n).toNat

end

end A182830.P7639431227046851292

namespace A182830

/-- `A182828(n+1)+A108411(A099375(n))` -/
def P7639431227046851292.Spec : Prop :=
  ∀ n, P7639431227046851292.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P7863956333385284302

`A014682(A158405(n+1))*A140303(n)`
-/

namespace A182830.P7863956333385284302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A158405 (n + 1)).toNat * A140303 n

end

end A182830.P7863956333385284302

namespace A182830

/-- `A014682(A158405(n+1))*A140303(n)` -/
def P7863956333385284302.Spec : Prop :=
  ∀ n, P7863956333385284302.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P5603420703956554889

`A001651(2*A002260(n+1))*A140303(n)`
-/

namespace A182830.P5603420703956554889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (2 * A002260 (n + 1)).toNat * A140303 n

end

end A182830.P5603420703956554889

namespace A182830

/-- `A001651(2*A002260(n+1))*A140303(n)` -/
def P5603420703956554889.Spec : Prop :=
  ∀ n, P5603420703956554889.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P3850143833558982421

`A000244(A025581(n))*A016789(A002262(n))`
-/

namespace A182830.P3850143833558982421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A025581 n).toNat * A016789 (A002262 n).toNat

end

end A182830.P3850143833558982421

namespace A182830

/-- `A000244(A025581(n))*A016789(A002262(n))` -/
def P3850143833558982421.Spec : Prop :=
  ∀ n, P3850143833558982421.a n = A182830 (n + 1)

end A182830

/-! ## A182830.P12998601487096336611

`(A048785(A059268(n))+1)*A140303(n)`
-/

namespace A182830.P12998601487096336611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048785 (A059268 n).toNat + 1) * A140303 n

end

end A182830.P12998601487096336611

namespace A182830

/-- `(A048785(A059268(n))+1)*A140303(n)` -/
def P12998601487096336611.Spec : Prop :=
  ∀ n, P12998601487096336611.a n = A182830 (n + 1)

end A182830

/-!
# A182832: Joint-rank array of numbers j*r^(i-1), where r=1+sqrt(3), read by antidiagonals.

The programs for A182832, there is no canonical definition to state claims against.
-/

/-! ## A182832.P11048281445407064859

`A323048(A182833(n+1)+1)`
-/

namespace A182832.P11048281445407064859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323048 (A182833 (n + 1) + 1).toNat

end

end A182832.P11048281445407064859

/-! ## A182832.P7178815639192091282

`or(A179827(A049969(n+1)), A182833(n+1))`
-/

namespace A182832.P7178815639192091282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A179827 (A049969 (n + 1)).toNat) (A182833 (n + 1))

end

end A182832.P7178815639192091282

/-! ## A182832.P12619617896246559644

`or(A182833(n+1), A254379(A124441(n+1)))`
-/

namespace A182832.P12619617896246559644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A182833 (n + 1)) (A254379 (A124441 (n + 1)).toNat)

end

end A182832.P12619617896246559644

/-! ## A182832.P10436911818600531913

`or(A134667(A141214(2*n)), A182833(n+1))`
-/

namespace A182832.P10436911818600531913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A134667 (A141214 (2 * n)).toNat) (A182833 (n + 1))

end

end A182832.P10436911818600531913

/-! ## A182832.P998834854838796293

`A182833(A077168(n))`
-/

namespace A182832.P998834854838796293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182833 (A077168 n).toNat

end

end A182832.P998834854838796293

/-!
# A182833: Joint-rank array of the numbers j*e^(i-1), read by antidiagonals.

The programs for A182833, there is no canonical definition to state claims against.
-/

/-! ## A182833.P8519483179895905645

`A182832(n+1)-A102683(A182869(2*(n+1)))`
-/

namespace A182833.P8519483179895905645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182832 (n + 1) - A102683 (A182869 (2 * (n + 1))).toNat

end

end A182833.P8519483179895905645

/-! ## A182833.P15373097274173812503

`A182832(n+1)-A123740(A123757(n+2))`
-/

namespace A182833.P15373097274173812503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182832 (n + 1) - A123740 (A123757 (n + 2)).toNat

end

end A182833.P15373097274173812503

/-! ## A182833.P17070946920152122051

`A182832(n+1)-A178333(A145750(n+1))`
-/

namespace A182833.P17070946920152122051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182832 (n + 1) - A178333 (A145750 (n + 1)).toNat

end

end A182833.P17070946920152122051

/-!
# A182834: Complement of A007590, except for initial zeros.

The programs for A182834, the canonical program `A182834.P3760204480759781288` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182834 has offset 1).

The definition of A182834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182834.P3760204480759781288

`n+1+floor(sqrt(2*(n+1)-2))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182834

/-- `n+1+floor(sqrt(2*(n+1)-2))` -/
def P3760204480759781288.Spec : Prop :=
  ∀ n, P3760204480759781288.a n = A182834 (n + 1)

theorem P3760204480759781288.correct : P3760204480759781288.Spec := by
  intro n
  simp only [A182834, Nat.add_sub_cancel]

end A182834

/-! ## A182834.P3436060765212009553

`comp[∑[and(n, -2)]]`
-/

namespace A182834.P3436060765212009553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P3436060765212009553

namespace A182834

/-- `comp[∑[and(n, -2)]]` -/
def P3436060765212009553.Spec : Prop :=
  ∀ n, (P3436060765212009553.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P1761757765817732526

`comp[∑[or(1, n)-1]]`
-/

namespace A182834.P1761757765817732526
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P1761757765817732526

namespace A182834

/-- `comp[∑[or(1, n)-1]]` -/
def P1761757765817732526.Spec : Prop :=
  ∀ n, (P1761757765817732526.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P11860390574182118816

`fp[n²/2]+n`
-/

namespace A182834.P11860390574182118816
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + n

end

end A182834.P11860390574182118816

namespace A182834

/-- `fp[n²/2]+n` -/
def P11860390574182118816.Spec : Prop :=
  ∀ n, (P11860390574182118816.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P11429313398538684665

`comp[∑[n%2+n]]`
-/

namespace A182834.P11429313398538684665
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A182834.P11429313398538684665

namespace A182834

/-- `comp[∑[n%2+n]]` -/
def P11429313398538684665.Spec : Prop :=
  ∀ n, (P11429313398538684665.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P1009281068342229726

`comp[floor(col(n)²/2)]`
-/

namespace A182834.P1009281068342229726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.triCol n ^ 2 : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P1009281068342229726

namespace A182834

/-- `comp[floor(col(n)²/2)]` -/
def P1009281068342229726.Spec : Prop :=
  ∀ n, (P1009281068342229726.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P16203036951876897413

`comp[floor(row(n)²/2)]`
-/

namespace A182834.P16203036951876897413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.triRow n ^ 2 : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P16203036951876897413

namespace A182834

/-- `comp[floor(row(n)²/2)]` -/
def P16203036951876897413.Spec : Prop :=
  ∀ n, (P16203036951876897413.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P1741518403777130818

`comp[floor(or(1, n²)/2)]`
-/

namespace A182834.P1741518403777130818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 (n ^ 2) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P1741518403777130818

namespace A182834

/-- `comp[floor(or(1, n²)/2)]` -/
def P1741518403777130818.Spec : Prop :=
  ∀ n, (P1741518403777130818.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P16042161004519849490

`comp[floor(xor(1, n²)/2)]`
-/

namespace A182834.P16042161004519849490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (n ^ 2) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P16042161004519849490

namespace A182834

/-- `comp[floor(xor(1, n²)/2)]` -/
def P16042161004519849490.Spec : Prop :=
  ∀ n, (P16042161004519849490.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P1562713651117181860

`∑[char[∑[or(1, n)]]+1]`
-/

namespace A182834.P1562713651117181860
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182834.P1562713651117181860

namespace A182834

/-- `∑[char[∑[or(1, n)]]+1]` -/
def P1562713651117181860.Spec : Prop :=
  ∀ n, (P1562713651117181860.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P17111466524078101121

`comp[∑[a(n-2)+2]]` with `a(0)=0, a(1)=0`
-/

namespace A182834.P17111466524078101121
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  f2 (n - 2) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A182834.P17111466524078101121

namespace A182834

/-- `comp[∑[a(n-2)+2]]` -/
def P17111466524078101121.Spec : Prop :=
  ∀ n, (P17111466524078101121.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P18441237132341255216

`comp[∑[∑[2-a(n-1)]]]` with `a(0)=0`
-/

namespace A182834.P18441237132341255216
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  2 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P18441237132341255216

namespace A182834

/-- `comp[∑[∑[2-a(n-1)]]]` -/
def P18441237132341255216.Spec : Prop :=
  ∀ n, (P18441237132341255216.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P4029964516869934784

`comp[a(n-2)+2*n]` with `a(0)=0, a(1)=2`
-/

namespace A182834.P4029964516869934784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 2) + 2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A182834.P4029964516869934784

namespace A182834

/-- `comp[a(n-2)+2*n]` -/
def P4029964516869934784.Spec : Prop :=
  ∀ n, (P4029964516869934784.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P109323436866888839

`comp[a(n-2)+n+n]` with `a(0)=0, a(1)=2`
-/

namespace A182834.P109323436866888839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 2) + n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A182834.P109323436866888839

namespace A182834

/-- `comp[a(n-2)+n+n]` -/
def P109323436866888839.Spec : Prop :=
  ∀ n, (P109323436866888839.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P2853326945442204510

`fp[n+1-sqrt(2*n+1)]`
-/

namespace A182834.P2853326945442204510
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) - Real.sqrt (2 * n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A182834.P2853326945442204510

namespace A182834

/-- `fp[n+1-sqrt(2*n+1)]` -/
def P2853326945442204510.Spec : Prop :=
  ∀ n, (P2853326945442204510.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P15436407116277672586

`comp[n²-a(n-1)-n]` with `a(0)=0`
-/

namespace A182834.P15436407116277672586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n ^ 2 : ℤ) - f1 (n - 1) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P15436407116277672586

namespace A182834

/-- `comp[n²-a(n-1)-n]` -/
def P15436407116277672586.Spec : Prop :=
  ∀ n, (P15436407116277672586.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P6642583225291164334

`1-floor(n*(n/(a(n-1)+2)-2))` with `a(0)=1`
-/

namespace A182834.P6642583225291164334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - ⌊(n : ℚ) * ((n : ℚ) / (a (n - 1) + 2 : ℚ) - 2)⌋

end

end A182834.P6642583225291164334

namespace A182834

/-- `1-floor(n*(n/(a(n-1)+2)-2))` -/
def P6642583225291164334.Spec : Prop :=
  ∀ n, P6642583225291164334.a n = A182834 (n + 1)

end A182834

/-! ## A182834.P1757080909058288475

`comp[A007590(n)]`
-/

namespace A182834.P1757080909058288475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182834.P1757080909058288475

namespace A182834

/-- `comp[A007590(n)]` -/
def P1757080909058288475.Spec : Prop :=
  ∀ n, (P1757080909058288475.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P13730831715577309540

`∑[char[A008818(2*n)]+1]`
-/

namespace A182834.P13730831715577309540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008818 (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182834.P13730831715577309540

namespace A182834

/-- `∑[char[A008818(2*n)]+1]` -/
def P13730831715577309540.Spec : Prop :=
  ∀ n, (P13730831715577309540.a n : ℤ) = A182834 (n + 1)

end A182834

/-! ## A182834.P13337693565889704752

`ceil(sqrt(A004273(n+1))+n)`
-/

namespace A182834.P13337693565889704752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A004273 (n + 1) : ℝ) + (n : ℝ)⌉

end

end A182834.P13337693565889704752

namespace A182834

/-- `ceil(sqrt(A004273(n+1))+n)` -/
def P13337693565889704752.Spec : Prop :=
  ∀ n, P13337693565889704752.a n = A182834 (n + 1)

end A182834

/-!
# A182835: n+floor(sqrt(2n+3)), complement of A179207.

The programs for A182835, the canonical program `A182835.P17568416291019306327` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182835 has offset 1).

The definition of A182835 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1+floor(sqrt(2*(n+1)+3))` (program `A182835.P17568416291019306327`, by `A182835.P17568416291019306327.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A182835.P17568416291019306327

`n+1+floor(sqrt(2*(n+1)+3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182835

/-- `n+1+floor(sqrt(2*(n+1)+3))` -/
def P17568416291019306327.Spec : Prop :=
  ∀ n, (P17568416291019306327.a n : ℤ) = A182835 (n + 1)

theorem P17568416291019306327.correct : P17568416291019306327.Spec := by
  intro n
  simp only [A182835, Nat.add_sub_cancel]

end A182835

/-! ## A182835.P10937408560399579145

`ceil(record[sqrt(xor(2, n+4))]+n)`
-/

namespace A182835.P10937408560399579145
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.xor 2 (n + 4) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℝ)⌉

end

end A182835.P10937408560399579145

namespace A182835

/-- `ceil(record[sqrt(xor(2, n+4))]+n)` -/
def P10937408560399579145.Spec : Prop :=
  ∀ n, P10937408560399579145.a n = A182835 (n + 1)

end A182835

/-! ## A182835.P8785396684229476612

`ceil(sqrt(or(2, 2*(n+2)))+n)`
-/

namespace A182835.P8785396684229476612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.lor 2 (2 * (n + 2)) : ℝ) + (n : ℝ)⌉

end

end A182835.P8785396684229476612

namespace A182835

/-- `ceil(sqrt(or(2, 2*(n+2)))+n)` -/
def P8785396684229476612.Spec : Prop :=
  ∀ n, P8785396684229476612.a n = A182835 (n + 1)

end A182835

/-! ## A182835.P12218138235333973315

`ceil(sqrt(2*(xor(1, n)+3))+n)`
-/

namespace A182835.P12218138235333973315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * (Nat.xor 1 n + 3) : ℝ) + (n : ℝ)⌉

end

end A182835.P12218138235333973315

namespace A182835

/-- `ceil(sqrt(2*(xor(1, n)+3))+n)` -/
def P12218138235333973315.Spec : Prop :=
  ∀ n, P12218138235333973315.a n = A182835 (n + 1)

end A182835

/-! ## A182835.P12873157009992101719

`fp[n+1-sqrt(2*(n+3))]`
-/

namespace A182835.P12873157009992101719
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) - Real.sqrt (2 * (n + 3) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A182835.P12873157009992101719

namespace A182835

/-- `fp[n+1-sqrt(2*(n+3))]` -/
def P12873157009992101719.Spec : Prop :=
  ∀ n, (P12873157009992101719.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P3108798891648373418

`comp[∑[(n-3)%2+n]]+1`
-/

namespace A182835.P3108798891648373418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 3) 2 + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A182835.P3108798891648373418

namespace A182835

/-- `comp[∑[(n-3)%2+n]]+1` -/
def P3108798891648373418.Spec : Prop :=
  ∀ n, (P3108798891648373418.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P11340188530323680122

`comp[∑[n-1-gcd(2, n)]]+2`
-/

namespace A182835.P11340188530323680122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - (Nat.gcd 2 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A182835.P11340188530323680122

namespace A182835

/-- `comp[∑[n-1-gcd(2, n)]]+2` -/
def P11340188530323680122.Spec : Prop :=
  ∀ n, (P11340188530323680122.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P6724313154601784431

`comp[∑[and(n, -2)+1]-5]+2`
-/

namespace A182835.P6724313154601784431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A182835.P6724313154601784431

namespace A182835

/-- `comp[∑[and(n, -2)+1]-5]+2` -/
def P6724313154601784431.Spec : Prop :=
  ∀ n, (P6724313154601784431.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P1913466440613783253

`ceil(sqrt(2*and(n+4, -2))+n)`
-/

namespace A182835.P1913466440613783253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * Int.land (n + 4 : ℤ) (-2) : ℝ) + (n : ℝ)⌉

end

end A182835.P1913466440613783253

namespace A182835

/-- `ceil(sqrt(2*and(n+4, -2))+n)` -/
def P1913466440613783253.Spec : Prop :=
  ∀ n, P1913466440613783253.a n = A182835 (n + 1)

end A182835

/-! ## A182835.P300267144698433718

`comp[a(n-1)+or(1, n)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A182835.P300267144698433718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  f1 (n - 1) + Nat.lor 1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A182835.P300267144698433718

namespace A182835

/-- `comp[a(n-1)+or(1, n)]` -/
def P300267144698433718.Spec : Prop :=
  ∀ n, (P300267144698433718.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P4967692518626595007

`floor(sqrt(a(n-1)+a(n-1)+8)+n)` with `a(0)=3`
-/

namespace A182835.P4967692518626595007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊Real.sqrt (a (n - 1) + (a (n - 1) + 8) : ℝ) + (n : ℝ)⌋

end

end A182835.P4967692518626595007

namespace A182835

/-- `floor(sqrt(a(n-1)+a(n-1)+8)+n)` -/
def P4967692518626595007.Spec : Prop :=
  ∀ n, P4967692518626595007.a n = A182835 (n + 1)

end A182835

/-! ## A182835.P12470392425623538921

`comp[∑[a(n-2)+2]]` with `a(0)=1, a(1)=-1, a(2)=-1, a(3)=-1, a(4)=1, a(5)=-1, a(6)=-1, a(7)=1`
-/

namespace A182835.P12470392425623538921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, -1, -1, 1, -1, -1, 1] fun n f2 =>
  f2 (n - 2) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182835.P12470392425623538921

namespace A182835

/-- `comp[∑[a(n-2)+2]]` -/
def P12470392425623538921.Spec : Prop :=
  ∀ n, (P12470392425623538921.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P16854700893019825267

`comp[abs(2-A000982(n))-1]`
-/

namespace A182835.P16854700893019825267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A000982 n| - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182835.P16854700893019825267

namespace A182835

/-- `comp[abs(2-A000982(n))-1]` -/
def P16854700893019825267.Spec : Prop :=
  ∀ n, (P16854700893019825267.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P11527729898807005735

`comp[abs(A001068(2*n)-∑[n])-1]`
-/

namespace A182835.P11527729898807005735
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001068 (2 * n) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)| - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A182835.P11527729898807005735

namespace A182835

/-- `comp[abs(A001068(2*n)-∑[n])-1]` -/
def P11527729898807005735.Spec : Prop :=
  ∀ n, (P11527729898807005735.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P6940863670378047238

`A023443(A183573(n+2))`
-/

namespace A182835.P6940863670378047238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A183573 (n + 2)).toNat

end

end A182835.P6940863670378047238

namespace A182835

/-- `A023443(A183573(n+2))` -/
def P6940863670378047238.Spec : Prop :=
  ∀ n, P6940863670378047238.a n = A182835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6940863670378047238.correct : P6940863670378047238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A182835] [A182835.P6940863670378047238.a, A182835.P17568416291019306327.a] [A023443, A023443.P2966051066474347068.a, A183573, A183573.P10860664594631500250.a]

end A182835

/-! ## A182835.P6656177262026396170

`lt[2, A116482(2*(n+2))]`
-/

namespace A182835.P6656177262026396170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116482 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A182835.P6656177262026396170

namespace A182835

/-- `lt[2, A116482(2*(n+2))]` -/
def P6656177262026396170.Spec : Prop :=
  ∀ n, (P6656177262026396170.a n : ℤ) = A182835 (n + 1)

end A182835

/-! ## A182835.P9772965168562323088

`ceil(sqrt(A020725(2*n+5))+n)`
-/

namespace A182835.P9772965168562323088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A020725 (2 * n + 5) : ℝ) + (n : ℝ)⌉

end

end A182835.P9772965168562323088

namespace A182835

/-- `ceil(sqrt(A020725(2*n+5))+n)` -/
def P9772965168562323088.Spec : Prop :=
  ∀ n, P9772965168562323088.a n = A182835 (n + 1)

end A182835

/-! ## A182835.P11537627635387488586

`A103128(A047838(A183573(A103128(A116940(n+1)))))`
-/

namespace A182835.P11537627635387488586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A047838 (A183573 (A103128 (A116940 (n + 1)).toNat).toNat).toNat).toNat

end

end A182835.P11537627635387488586

namespace A182835

/-- `A103128(A047838(A183573(A103128(A116940(n+1)))))` -/
def P11537627635387488586.Spec : Prop :=
  ∀ n, P11537627635387488586.a n = A182835 (n + 1)

end A182835

/-!
# A182836: Toothpick sequence starting at the vertex of the outside corner of an infinite 120-degree wedge on hexagonal net.

The programs for A182836, there is no canonical definition to state claims against.
-/

/-! ## A182836.P9251179960289133075

`∑[A182837(n)]`
-/

namespace A182836.P9251179960289133075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182837 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182836.P9251179960289133075

/-! ## A182836.P4073911284402030727

`∑[A157477(A194271(n))]`
-/

namespace A182836.P4073911284402030727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157477 (A194271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182836.P4073911284402030727

/-! ## A182836.P7048266116145580901

`∑[A212831(A194701(n))]`
-/

namespace A182836.P7048266116145580901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212831 (A194701 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182836.P7048266116145580901

/-! ## A182836.P10350821080715648735

`2*A161206(n)-A139250(n)`
-/

namespace A182836.P10350821080715648735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161206 n - A139250 n

end

end A182836.P10350821080715648735

/-! ## A182836.P14725446809402383479

`2*A161206(n)-A182634(n)`
-/

namespace A182836.P14725446809402383479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161206 n - A182634 n

end

end A182836.P14725446809402383479

/-!
# A182838: H-toothpick sequence in the first quadrant starting with a D-toothpick placed on the diagonal [(0,1), (1,2)] (see Comments for precise definition).

The programs for A182838, there is no canonical definition to state claims against.
-/

/-! ## A182838.P10219565935566712449

`(A182840(n+1)+A267458(n+1)-2)/4`
-/

namespace A182838.P10219565935566712449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182840 (n + 1) + A267458 (n + 1) - 2 : ℚ) / 4

end

end A182838.P10219565935566712449

/-! ## A182838.P3306989558459338394

`∑[A182839(n)]`
-/

namespace A182838.P3306989558459338394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182839 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182838.P3306989558459338394

/-! ## A182838.P398688160997411183

`∑[round(Δ[A182840(n)/4])]`
-/

namespace A182838.P398688160997411183
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182840 n : ℚ) / 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182838.P398688160997411183

/-! ## A182838.P1557773844544950442

`∑[round(A182841(n+1)/4)]`
-/

namespace A182838.P1557773844544950442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A182841 (n + 1) : ℚ) / 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182838.P1557773844544950442

/-! ## A182838.P325091483748848530

`floor((A182840(1+n)+n)/4)`
-/

namespace A182838.P325091483748848530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A182840 (1 + n) + (n : ℤ) : ℚ) / 4⌋

end

end A182838.P325091483748848530

/-!
# A182839: Number of toothpicks and D-toothpicks added at n-th stage to the H-toothpick structure of A182838.

The programs for A182839, there is no canonical definition to state claims against.
-/

/-! ## A182839.P4800121783576240045

`round(Δ[A182840(n)/4])`
-/

namespace A182839.P4800121783576240045
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182840 n : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A182839.P4800121783576240045

/-! ## A182839.P830971210143156596

`round(A182841(n+1)/4)`
-/

namespace A182839.P830971210143156596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A182841 (n + 1) : ℚ) / 4)

end

end A182839.P830971210143156596

/-! ## A182839.P3048627995344770978

`A026922(A182841(n+1))`
-/

namespace A182839.P3048627995344770978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (A182841 (n + 1)).toNat

end

end A182839.P3048627995344770978

/-! ## A182839.P13938285265231762268

`A002265(Δ[A182840(n)]+2)`
-/

namespace A182839.P13938285265231762268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (f1 (n + 1) - f1 n + 2).toNat

end

end A182839.P13938285265231762268

/-! ## A182839.P448770764142281763

`Δ[A182838(log2(ceil(2^(n-1))))]`
-/

namespace A182839.P448770764142281763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182838 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182839.P448770764142281763

/-!
# A182840: Toothpick sequence on hexagonal net.

The programs for A182840, there is no canonical definition to state claims against.
-/

/-! ## A182840.P7241701567153665159

`∑[A182841(n)]`
-/

namespace A182840.P7241701567153665159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182840.P7241701567153665159

/-! ## A182840.P17223805787371841218

`A182841(A028310(n))+a(n-1)` with `a(0)=0`
-/

namespace A182840.P17223805787371841218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A182841 (A028310 n).toNat + a (n - 1)

end

end A182840.P17223805787371841218

/-! ## A182840.P16082263693113165415

`A182841(n)+a(n-1)-A000038(n)` with `a(0)=0`
-/

namespace A182840.P16082263693113165415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A182841 n + a (n - 1) - A000038 n

end

end A182840.P16082263693113165415

/-! ## A182840.P12317125220919368088

`A255563(a(n-1))+A182841(n)` with `a(0)=0`
-/

namespace A182840.P12317125220919368088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A255563 (a (n - 1)).toNat + A182841 n

end

end A182840.P12317125220919368088

/-! ## A182840.P2229405488327105592

`A109613(A182841(n)+a(n-1))` with `a(0)=0`
-/

namespace A182840.P2229405488327105592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A109613 (A182841 n + a (n - 1)).toNat

end

end A182840.P2229405488327105592

/-!
# A182841: Number of toothpicks added at n-th stage in the toothpick structure of A182840.

The programs for A182841, there is no canonical definition to state claims against.
-/

/-! ## A182841.P18216342763787702293

`Δ[A182840(n-ceil(n/(n+1)))]`
-/

namespace A182841.P18216342763787702293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182840 ((n : ℤ) - ⌈(n : ℚ) / (n + 1 : ℚ)⌉).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182841.P18216342763787702293

/-! ## A182841.P15498544264956612940

`A182840(n)-A182840(floor(n²/(n+1)))`
-/

namespace A182841.P15498544264956612940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182840 n - A182840 ⌊(n ^ 2 : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A182841.P15498544264956612940

/-! ## A182841.P14873780901513018354

`Δ[A182840(A000007(n)+n-A057427(n))]%(n+1)²`
-/

namespace A182841.P14873780901513018354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182840 (A000007 n + (n : ℤ) - A057427 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) ((n + 1) ^ 2 : ℤ)

end

end A182841.P14873780901513018354

/-!
# A182842: a(n) = A182841(n+2)/2.

The programs for A182842, there is no canonical definition to state claims against.
-/

/-! ## A182842.P4199020523297368692

`A182841(n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A182842.P4199020523297368692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182841 (n + 2) : ℚ) / 2

end

end A182842.P4199020523297368692

/-! ## A182842.P8178209855920665750

`Δ[A182840(1+n)/2]`
-/

namespace A182842.P8178209855920665750
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182840 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182842.P8178209855920665750

/-! ## A182842.P2489652582969464171

`A004525(A182841(n+2))`
-/

namespace A182842.P2489652582969464171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A182841 (n + 2)).toNat

end

end A182842.P2489652582969464171

/-! ## A182842.P11635435657237969770

`A008619(A182841(n+2)-1)`
-/

namespace A182842.P11635435657237969770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A182841 (n + 2) - 1).toNat

end

end A182842.P11635435657237969770

/-! ## A182842.P3478663172738264203

`A002265(Δ[2*A182840(n+1)])`
-/

namespace A182842.P3478663172738264203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A182840 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (f1 (n + 1) - f1 n).toNat

end

end A182842.P3478663172738264203

/-! ## A182842.P12922684427980437647

`A178573(n+1)-and(1, A014342(n+1))`
-/

namespace A182842.P12922684427980437647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178573 (n + 1) - Int.land 1 (A014342 (n + 1))

end

end A182842.P12922684427980437647

/-! ## A182842.P10350511972957715666

`A178573(n+1)-A000035(A086520(n))`
-/

namespace A182842.P10350511972957715666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178573 (n + 1) - A000035 (A086520 n).toNat

end

end A182842.P10350511972957715666

/-!
# A182843: Number of composite integers greater than or equal to n whose proper divisors are all less than n.

The programs for A182843, the canonical program `A182843.P858511743846131423` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182843 has offset 1).

The definition of A182843 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182843.P858511743846131423

`∑[A286477(abs(1-n)+1)]-n-2`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A182843

/-- `∑[A286477(abs(1-n)+1)]-n-2` -/
def P858511743846131423.Spec : Prop :=
  ∀ n, P858511743846131423.a n = A182843 (n + 1)

theorem P858511743846131423.correct : P858511743846131423.Spec := by
  intro n
  simp only [A182843, Nat.add_sub_cancel]

end A182843

/-! ## A182843.P2888177287201046738

`∑[A286477(A028310(n))-1]`
-/

namespace A182843.P2888177287201046738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (A028310 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182843.P2888177287201046738

namespace A182843

/-- `∑[A286477(A028310(n))-1]` -/
def P2888177287201046738.Spec : Prop :=
  ∀ n, P2888177287201046738.a n = A182843 (n + 1)

end A182843

/-! ## A182843.P16314049166664601988

`∑[A286477(A263313(n)+1)-1]`
-/

namespace A182843.P16314049166664601988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (A263313 n + 1).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182843.P16314049166664601988

namespace A182843

/-- `∑[A286477(A263313(n)+1)-1]` -/
def P16314049166664601988.Spec : Prop :=
  ∀ n, P16314049166664601988.a n = A182843 (n + 1)

end A182843

/-! ## A182843.P11452821715864965325

`∑[A286477(A000007(n)+n)]-(n+1)`
-/

namespace A182843.P11452821715864965325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A182843.P11452821715864965325

namespace A182843

/-- `∑[A286477(A000007(n)+n)]-(n+1)` -/
def P11452821715864965325.Spec : Prop :=
  ∀ n, P11452821715864965325.a n = A182843 (n + 1)

end A182843

/-! ## A182843.P13106126217801033586

`∑[A286477(n+1)]-(A286477(n+1)+n)`
-/

namespace A182843.P13106126217801033586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A286477 (n + 1) + (n : ℤ))

end

end A182843.P13106126217801033586

namespace A182843

/-- `∑[A286477(n+1)]-(A286477(n+1)+n)` -/
def P13106126217801033586.Spec : Prop :=
  ∀ n, P13106126217801033586.a n = A182843 (n + 1)

end A182843

/-! ## A182843.P6950729735387233142

`∑[A023443(A286477(A028310(n)))]`
-/

namespace A182843.P6950729735387233142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A286477 (A028310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182843.P6950729735387233142

namespace A182843

/-- `∑[A023443(A286477(A028310(n)))]` -/
def P6950729735387233142.Spec : Prop :=
  ∀ n, P6950729735387233142.a n = A182843 (n + 1)

end A182843

/-! ## A182843.P16099138091463333600

`A001478(n+1)+∑[A286477(A028310(n))]`
-/

namespace A182843.P16099138091463333600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182843.P16099138091463333600

namespace A182843

/-- `A001478(n+1)+∑[A286477(A028310(n))]` -/
def P16099138091463333600.Spec : Prop :=
  ∀ n, P16099138091463333600.a n = A182843 (n + 1)

end A182843

/-!
# A182844: a(0)=0: a(n)=A002865(2*n)+A002865(2*n+1), n>=1.

The programs for A182844, there is no canonical definition to state claims against.
-/

/-! ## A182844.P4483028030874367028

`A027336(2*n+1)*A057427(n)`
-/

namespace A182844.P4483028030874367028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * n + 1) * A057427 n

end

end A182844.P4483028030874367028

/-! ## A182844.P8219627540114999948

`A027336(2*n+1)*A179184(n+2)`
-/

namespace A182844.P8219627540114999948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * n + 1) * A179184 (n + 2)

end

end A182844.P8219627540114999948

/-! ## A182844.P14719456839424378338

`A027336(2*n+1)-A036987(2*n)`
-/

namespace A182844.P14719456839424378338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * n + 1) - A036987 (2 * n)

end

end A182844.P14719456839424378338

/-! ## A182844.P17709668886211144933

`A002865(2*n+1)+A232697(2*n)-1`
-/

namespace A182844.P17709668886211144933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) + (A232697 (2 * n) - 1)

end

end A182844.P17709668886211144933

/-! ## A182844.P8208059332746248596

`A117995(2*n+1)+A232697(2*n)-1`
-/

namespace A182844.P8208059332746248596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117995 (2 * n + 1) + (A232697 (2 * n) - 1)

end

end A182844.P8208059332746248596

/-! ## A182844.P1434974391309111253

`A232697(2*n+1)+A232697(2*n)-2`
-/

namespace A182844.P1434974391309111253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232697 (2 * n + 1) + (A232697 (2 * n) - 2)

end

end A182844.P1434974391309111253

/-! ## A182844.P16334195838694926991

`A027336(2*n+1)-A065033(2*n)+n`
-/

namespace A182844.P16334195838694926991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * n + 1) - A065033 (2 * n) + (n : ℤ)

end

end A182844.P16334195838694926991

/-! ## A182844.P4900646703994449978

`A002865(2*n+1)+A002865(A004277(n))`
-/

namespace A182844.P4900646703994449978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) + A002865 (A004277 n).toNat

end

end A182844.P4900646703994449978

/-! ## A182844.P16469856068026873897

`A002865(2*n+1)+A002865(A028310(2*n))`
-/

namespace A182844.P16469856068026873897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) + A002865 (A028310 (2 * n)).toNat

end

end A182844.P16469856068026873897

/-! ## A182844.P5647232494982537118

`A002865(2*n+1)+A002865(2*n)-A000007(n)`
-/

namespace A182844.P5647232494982537118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) + (A002865 (2 * n) - A000007 n)

end

end A182844.P5647232494982537118

/-! ## A182844.P17925645425506567806

`A002865(2*n+1)+A002865(2*n)*A057427(n)`
-/

namespace A182844.P17925645425506567806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) + A002865 (2 * n) * A057427 n

end

end A182844.P17925645425506567806

/-! ## A182844.P8456101329848851094

`A002865(2*n+1)-A002865(2*n)*A057428(n)`
-/

namespace A182844.P8456101329848851094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) - A002865 (2 * n) * A057428 n

end

end A182844.P8456101329848851094

/-! ## A182844.P17326598939947680394

`A002865(2*n+1)+A002865(2*n)-A033322(n+2)`
-/

namespace A182844.P17326598939947680394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1) + (A002865 (2 * n) - A033322 (n + 2))

end

end A182844.P17326598939947680394

/-! ## A182844.P7464958872250502301

`record[Δ[A000041(or(1, n))]]`
-/

namespace A182844.P7464958872250502301
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Nat.lor 1 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182844.P7464958872250502301

/-! ## A182844.P12263995576431044566

`Δ[A000041(abs(1-2*n))]`
-/

namespace A182844.P12263995576431044566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 |1 - (2 * n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182844.P12263995576431044566

/-! ## A182844.P9383409806428701091

`record[Δ[A000041(A109613(n))]]`
-/

namespace A182844.P9383409806428701091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A109613 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182844.P9383409806428701091

/-! ## A182844.P18052675446935919018

`A000041(2*n+1)-A000041(floor((2*n)²/(2*n+1)))`
-/

namespace A182844.P18052675446935919018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n + 1) - A000041 ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋.toNat

end

end A182844.P18052675446935919018

/-! ## A182844.P13043271384285183888

`record[Δ[A000041(A006257(n))]]`
-/

namespace A182844.P13043271384285183888
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A006257 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182844.P13043271384285183888

/-! ## A182844.P12437269868602064934

`A027336(Δ[n²])%A002865(3*(n+1))`
-/

namespace A182844.P12437269868602064934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027336 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat) (A002865 (3 * (n + 1)))

end

end A182844.P12437269868602064934

/-! ## A182844.P9917530409385304638

`record[Δ[A000041(A352226(n+1))]]`
-/

namespace A182844.P9917530409385304638
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A352226 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182844.P9917530409385304638

/-!
# A182845: a(n) = A002865(2*n-1)+A002865(2*n).

The programs for A182845, there is no canonical definition to state claims against.
-/

/-! ## A182845.P13566671149365064021

`A002865(2*(n+1)-1)+A002865(2*(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A182845.P13566671149365064021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * (n + 1) - 1) + A002865 (2 * (n + 1))

end

end A182845.P13566671149365064021

/-! ## A182845.P1377880888102669117

`A027336(2*(n+1))`
-/

namespace A182845.P1377880888102669117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * (n + 1))

end

end A182845.P1377880888102669117

/-! ## A182845.P1285871887550883000

`A182747(n)+A182746(n+1)`
-/

namespace A182845.P1285871887550883000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182747 n + A182746 (n + 1)

end

end A182845.P1285871887550883000

/-! ## A182845.P3678060719885907357

`A263847(n+1)+A000041(n+1)`
-/

namespace A182845.P3678060719885907357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263847 (n + 1) + A000041 (n + 1)

end

end A182845.P3678060719885907357

/-! ## A182845.P5539709053011433650

`A182746(n+1)+A002865(2*n+1)`
-/

namespace A182845.P5539709053011433650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182746 (n + 1) + A002865 (2 * n + 1)

end

end A182845.P5539709053011433650

/-! ## A182845.P18366818587951772457

`A117298(2*(n+1))+A002865(2*n+1)`
-/

namespace A182845.P18366818587951772457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117298 (2 * (n + 1)) + A002865 (2 * n + 1)

end

end A182845.P18366818587951772457

/-! ## A182845.P13319776157579140811

`A187219(2*(n+1))+A002865(2*n+1)`
-/

namespace A182845.P13319776157579140811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (2 * (n + 1)) + A002865 (2 * n + 1)

end

end A182845.P13319776157579140811

/-! ## A182845.P10260404392476472058

`A117995(2*n+1)+A117298(2*(n+1))`
-/

namespace A182845.P10260404392476472058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117995 (2 * n + 1) + A117298 (2 * (n + 1))

end

end A182845.P10260404392476472058

/-! ## A182845.P3395751549559121710

`Δ[A058696(n)]`
-/

namespace A182845.P3395751549559121710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182845.P3395751549559121710

/-! ## A182845.P4466736006099156389

`Δ[A332706(n)]+1`
-/

namespace A182845.P4466736006099156389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A182845.P4466736006099156389

/-! ## A182845.P3998636854286410862

`Δ[A000041(2*n)]`
-/

namespace A182845.P3998636854286410862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182845.P3998636854286410862

/-! ## A182845.P843323775228330269

`Δ[A000065(2*n)]`
-/

namespace A182845.P843323775228330269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182845.P843323775228330269

/-! ## A182845.P9377080206506573599

`Δ[A058984(2*n)]+1`
-/

namespace A182845.P9377080206506573599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058984 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A182845.P9377080206506573599

/-! ## A182845.P8442938763200075680

`Δ[A133041(2*n)]-2`
-/

namespace A182845.P8442938763200075680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133041 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A182845.P8442938763200075680

/-! ## A182845.P2538775660154545831

`Δ[record[A000041(and(n, n+1))]]`
-/

namespace A182845.P2538775660154545831
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Nat.land n (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182845.P2538775660154545831

/-! ## A182845.P2288922811353731797

`A058696(n+1)-A058696(n)`
-/

namespace A182845.P2288922811353731797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 (n + 1) - A058696 n

end

end A182845.P2288922811353731797

/-! ## A182845.P636201836250379771

`A000041(2*(n+1))-A000041(2*(n+1)-2)`
-/

namespace A182845.P636201836250379771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * (n + 1)) - A000041 (2 * (n + 1) - 2)

end

end A182845.P636201836250379771

/-! ## A182845.P2135775412018188377

`A232623(n+1)+A002865(n)-A232623(n)`
-/

namespace A182845.P2135775412018188377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232623 (n + 1) + A002865 n - A232623 n

end

end A182845.P2135775412018188377

/-! ## A182845.P15164141963080888056

`Δ[A139582(2*n)/2]`
-/

namespace A182845.P15164141963080888056
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139582 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182845.P15164141963080888056

/-! ## A182845.P13439742003389371366

`record[Δ[A000041(A006257(n)+1)]]`
-/

namespace A182845.P13439742003389371366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A006257 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182845.P13439742003389371366

/-!
# A182846: Joint-rank array of the numbers j*(i-1+r), where r=sqrt(2), i>=1, j>=1, by antidiagonals.

The programs for A182846, there is no canonical definition to state claims against.
-/

/-! ## A182846.P12151809818006083159

`A292956(∑[char[∑[n]]]²-n)`
-/

namespace A182846.P12151809818006083159
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292956 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A182846.P12151809818006083159

/-! ## A182846.P3737901417490299604

`A292956(A038722(1-char[2]+n))-char[2]`
-/

namespace A182846.P3737901417490299604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292956 (A038722 (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat).toNat - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A182846.P3737901417490299604

/-!
# A182847: Joint-rank array of the numbers j*(i-1+r), where r=sqrt(3), i>=1, j>=1, by diagonals.

The programs for A182847, there is no canonical definition to state claims against.
-/

/-! ## A182847.P16600782828956745529

`A292957(∑[char[∑[n]]]²-n)`
-/

namespace A182847.P16600782828956745529
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292957 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A182847.P16600782828956745529

/-! ## A182847.P14243251648257803184

`A090106(A399410(n+1))`
-/

namespace A182847.P14243251648257803184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090106 (A399410 (n + 1)).toNat

end

end A182847.P14243251648257803184

/-! ## A182847.P8953782725583800407

`A399410(A187829(n+1))`
-/

namespace A182847.P8953782725583800407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399410 (A187829 (n + 1)).toNat

end

end A182847.P8953782725583800407

/-! ## A182847.P1213628980677149911

`A399410(A077168(n))`
-/

namespace A182847.P1213628980677149911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399410 (A077168 n).toNat

end

end A182847.P1213628980677149911

/-!
# A182848: Joint-rank array of the numbers j*(i-1+r), where r=sqrt(5), i>=1, j>=1, by antidiagonals.

The programs for A182848, there is no canonical definition to state claims against.
-/

/-! ## A182848.P13215204282716045374

`A292958(∑[char[∑[n]]]²-n)`
-/

namespace A182848.P13215204282716045374
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292958 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A182848.P13215204282716045374

/-!
# A182849: Joint-rank array of the numbers j*(i-1+r), where r = golden ratio = (1+sqrt(5))/2, and i>=1, j>=1, by antidiagonals.

The programs for A182849, there is no canonical definition to state claims against.
-/

/-! ## A182849.P2589724735048216995

`A292959(∑[char[∑[n]]]²-n)`
-/

namespace A182849.P2589724735048216995
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292959 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A182849.P2589724735048216995

/-! ## A182849.P3895033143366491809

`A399411(A187829(n+1))`
-/

namespace A182849.P3895033143366491809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399411 (A187829 (n + 1)).toNat

end

end A182849.P3895033143366491809

/-! ## A182849.P2305417182495686521

`A399411(A077168(n))`
-/

namespace A182849.P2305417182495686521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399411 (A077168 n).toNat

end

end A182849.P2305417182495686521

/-!
# A182850: a(n) = number of iterations that n requires to reach a fixed point under the x -> A181819(x) map.

The programs for A182850, the canonical program `A182850.P7145177471300876848` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182850 has offset 1).

The definition of A182850 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182850.P7145177471300876848

`a(A181819(n+1)-1)+1` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A182850

/-- `a(A181819(n+1)-1)+1` -/
def P7145177471300876848.Spec : Prop :=
  ∀ n, (P7145177471300876848.a n : ℤ) = A182850 (n + 1)

theorem P7145177471300876848.correct : P7145177471300876848.Spec := by
  intro n
  simp only [A182850, Nat.add_sub_cancel]

end A182850

/-! ## A182850.P2621371183282127247

`A323014(1-char[1]+n)`
-/

namespace A182850.P2621371183282127247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat

end

end A182850.P2621371183282127247

namespace A182850

/-- `A323014(1-char[1]+n)` -/
def P2621371183282127247.Spec : Prop :=
  ∀ n, P2621371183282127247.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P4321625925065405845

`xor(char[1], A323014(n+1))`
-/

namespace A182850.P4321625925065405845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A323014 (n + 1))

end

end A182850.P4321625925065405845

namespace A182850

/-- `xor(char[1], A323014(n+1))` -/
def P4321625925065405845.Spec : Prop :=
  ∀ n, P4321625925065405845.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P11287041974663220987

`floor(A304455(n+1)+atan(n))`
-/

namespace A182850.P11287041974663220987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A304455 (n + 1) : ℝ) + Real.arctan (n : ℝ)⌋

end

end A182850.P11287041974663220987

namespace A182850

/-- `floor(A304455(n+1)+atan(n))` -/
def P11287041974663220987.Spec : Prop :=
  ∀ n, P11287041974663220987.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P4359222371606416799

`A304455(n+1)+A157928(n)`
-/

namespace A182850.P4359222371606416799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1) + A157928 n

end

end A182850.P4359222371606416799

namespace A182850

/-- `A304455(n+1)+A157928(n)` -/
def P4359222371606416799.Spec : Prop :=
  ∀ n, P4359222371606416799.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P11427120933963637346

`A323014(n+1)+A159075(n)`
-/

namespace A182850.P11427120933963637346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (n + 1) + A159075 n

end

end A182850.P11427120933963637346

namespace A182850

/-- `A323014(n+1)+A159075(n)` -/
def P11427120933963637346.Spec : Prop :=
  ∀ n, P11427120933963637346.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P10082736523986042317

`A323014(n+1)-A063524(n)`
-/

namespace A182850.P10082736523986042317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (n + 1) - A063524 n

end

end A182850.P10082736523986042317

namespace A182850

/-- `A323014(n+1)-A063524(n)` -/
def P10082736523986042317.Spec : Prop :=
  ∀ n, P10082736523986042317.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P3729977156105720335

`A060576(n)*A323014(n+1)`
-/

namespace A182850.P3729977156105720335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n * A323014 (n + 1)

end

end A182850.P3729977156105720335

namespace A182850

/-- `A060576(n)*A323014(n+1)` -/
def P3729977156105720335.Spec : Prop :=
  ∀ n, P3729977156105720335.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P3397296274656871700

`A157928(n)*A323014(n+1)`
-/

namespace A182850.P3397296274656871700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n * A323014 (n + 1)

end

end A182850.P3397296274656871700

namespace A182850

/-- `A157928(n)*A323014(n+1)` -/
def P3397296274656871700.Spec : Prop :=
  ∀ n, P3397296274656871700.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P3510701088091593751

`A323014(n+1)%A036059(n)`
-/

namespace A182850.P3510701088091593751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323014 (n + 1)) (A036059 n)

end

end A182850.P3510701088091593751

namespace A182850

/-- `A323014(n+1)%A036059(n)` -/
def P3510701088091593751.Spec : Prop :=
  ∀ n, P3510701088091593751.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P5967788019726708728

`lcm(A105812(n), A323014(n+1))`
-/

namespace A182850.P5967788019726708728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A105812 n) (A323014 (n + 1))

end

end A182850.P5967788019726708728

namespace A182850

/-- `lcm(A105812(n), A323014(n+1))` -/
def P5967788019726708728.Spec : Prop :=
  ∀ n, (P5967788019726708728.a n : ℤ) = A182850 (n + 1)

end A182850

/-! ## A182850.P2317733433900151802

`and(A168093(n), A323014(n+1))`
-/

namespace A182850.P2317733433900151802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A168093 n) (A323014 (n + 1))

end

end A182850.P2317733433900151802

namespace A182850

/-- `and(A168093(n), A323014(n+1))` -/
def P2317733433900151802.Spec : Prop :=
  ∀ n, P2317733433900151802.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P11138579375345532225

`A304455(n+1)+A057427(A004526(n))`
-/

namespace A182850.P11138579375345532225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1) + A057427 (A004526 n).toNat

end

end A182850.P11138579375345532225

namespace A182850

/-- `A304455(n+1)+A057427(A004526(n))` -/
def P11138579375345532225.Spec : Prop :=
  ∀ n, P11138579375345532225.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P12453626957123514529

`A304455(n+1)+A046079(A151800(n))`
-/

namespace A182850.P12453626957123514529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1) + A046079 (A151800 n).toNat

end

end A182850.P12453626957123514529

namespace A182850

/-- `A304455(n+1)+A046079(A151800(n))` -/
def P12453626957123514529.Spec : Prop :=
  ∀ n, P12453626957123514529.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P5547064324190163008

`A304455(n+1)+A057427(n-A057427(n))`
-/

namespace A182850.P5547064324190163008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1) + A057427 ((n : ℤ) - A057427 n).toNat

end

end A182850.P5547064324190163008

namespace A182850

/-- `A304455(n+1)+A057427(n-A057427(n))` -/
def P5547064324190163008.Spec : Prop :=
  ∀ n, P5547064324190163008.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P16348427023610030414

`A304455(n+1)-A057428(A057428(n)+n)`
-/

namespace A182850.P16348427023610030414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1) - A057428 (A057428 n + (n : ℤ)).toNat

end

end A182850.P16348427023610030414

namespace A182850

/-- `A304455(n+1)-A057428(A057428(n)+n)` -/
def P16348427023610030414.Spec : Prop :=
  ∀ n, P16348427023610030414.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P16214671124409877592

`and(A323014(n+1), A336190(n))`
-/

namespace A182850.P16214671124409877592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A323014 (n + 1)) (A336190 n)

end

end A182850.P16214671124409877592

namespace A182850

/-- `and(A323014(n+1), A336190(n))` -/
def P16214671124409877592.Spec : Prop :=
  ∀ n, P16214671124409877592.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P7757190303412833685

`Δ[fp[A325277(n+3)]]`
-/

namespace A182850.P7757190303412833685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325277 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A182850.P7757190303412833685

namespace A182850

/-- `Δ[fp[A325277(n+3)]]` -/
def P7757190303412833685.Spec : Prop :=
  ∀ n, P7757190303412833685.a n = A182850 (n + 1)

end A182850

/-! ## A182850.P10347004827615963709

`and(A178885(n), A323014(n+1))`
-/

namespace A182850.P10347004827615963709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A178885 n) (A323014 (n + 1))

end

end A182850.P10347004827615963709

namespace A182850

/-- `and(A178885(n), A323014(n+1))` -/
def P10347004827615963709.Spec : Prop :=
  ∀ n, P10347004827615963709.a n = A182850 (n + 1)

end A182850

/-!
# A182851: Numbers k such that A182850(k) is odd.

The programs for A182851, the canonical program `A182851.P963729228746014216` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182851 has offset 1).

The definition of A182851 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8228 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182851.P6209192327935883785

`eq[A323014(n+2)%2, A057427(n)]+2`
-/

namespace A182851.P6209192327935883785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323014 (n + 2)) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A182851.P6209192327935883785

namespace A182851

/-- `eq[A323014(n+2)%2, A057427(n)]+2` -/
def P6209192327935883785.Spec : Prop :=
  ∀ n, (P6209192327935883785.a n : ℤ) = A182851 (n + 1)

end A182851

/-! ## A182851.P963729228746014216

`eq[1, A182850(1+n)%2]+1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A182851

/-- `eq[1, A182850(1+n)%2]+1` -/
def P963729228746014216.Spec : Prop :=
  ∀ n, (P963729228746014216.a n : ℤ) = A182851 (n + 1)

theorem P963729228746014216.correct : P963729228746014216.Spec := by
  intro n
  simp only [A182851, Nat.add_sub_cancel]

end A182851

/-! ## A182851.P16869583248072916537

`A020725(eq[1, A182850(n+1)%2])`
-/

namespace A182851.P16869583248072916537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182850 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182851.P16869583248072916537

namespace A182851

/-- `A020725(eq[1, A182850(n+1)%2])` -/
def P16869583248072916537.Spec : Prop :=
  ∀ n, P16869583248072916537.a n = A182851 (n + 1)

end A182851

/-! ## A182851.P9144169049529122331

`lt[1, A335324(3+a(A181819(n+1)-1))]+1` with `a(0)=0, a(1)=1`
-/

namespace A182851.P9144169049529122331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A335324 (3 + f2 (A181819 (n + 1) - 1).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A182851.P9144169049529122331

namespace A182851

/-- `lt[1, A335324(3+a(A181819(n+1)-1))]+1` -/
def P9144169049529122331.Spec : Prop :=
  ∀ n, (P9144169049529122331.a n : ℤ) = A182851 (n + 1)

end A182851

/-! ## A182851.P1604830764098302541

`filter[A171524(n+2), A353559(#)]`
-/

namespace A182851.P1604830764098302541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171524 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A182851.P1604830764098302541

namespace A182851

/-- `filter[A171524(n+2), A353559(#)]` -/
def P1604830764098302541.Spec : Prop :=
  ∀ n, P1604830764098302541.a n = A182851 (n + 1)

end A182851

/-!
# A182852: Numbers k such that A182850(k) is even.

The programs for A182852, the canonical program `A182852.P13592604751869987289` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182852 has offset 1).

The definition of A182852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182852.P13592604751869987289

`comp[A182851(n+1)-1]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A182852

/-- `comp[A182851(n+1)-1]+1` -/
def P13592604751869987289.Spec : Prop :=
  ∀ n, (P13592604751869987289.a n : ℤ) = A182852 (n + 1)

theorem P13592604751869987289.correct : P13592604751869987289.Spec := by
  intro n
  simp only [A182852, Nat.add_sub_cancel]

end A182852

/-! ## A182852.P7269923273599093748

`eq[0, A182850(1+n)%2]+1`
-/

namespace A182852.P7269923273599093748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182850 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182852.P7269923273599093748

namespace A182852

/-- `eq[0, A182850(1+n)%2]+1` -/
def P7269923273599093748.Spec : Prop :=
  ∀ n, (P7269923273599093748.a n : ℤ) = A182852 (n + 1)

end A182852

/-! ## A182852.P16991772837943042565

`eq[1, n^val(A182850(n+1)+1, 2)]+1`
-/

namespace A182852.P16991772837943042565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ SequenceMachineLib.valuation (A182850 (n + 1) + 1).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A182852.P16991772837943042565

namespace A182852

/-- `eq[1, n^val(A182850(n+1)+1, 2)]+1` -/
def P16991772837943042565.Spec : Prop :=
  ∀ n, (P16991772837943042565.a n : ℤ) = A182852 (n + 1)

end A182852

/-! ## A182852.P9246988786273439469

`eq[char[A182851(n+1)], A000007(n)]`
-/

namespace A182852.P9246988786273439469
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182851 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A182852.P9246988786273439469

namespace A182852

/-- `eq[char[A182851(n+1)], A000007(n)]` -/
def P9246988786273439469.Spec : Prop :=
  ∀ n, (P9246988786273439469.a n : ℤ) = A182852 (n + 1)

end A182852

/-! ## A182852.P11661465643297486333

`eq[char[A182851(n+1)], A000038(n)]`
-/

namespace A182852.P11661465643297486333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182851 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A182852.P11661465643297486333

namespace A182852

/-- `eq[char[A182851(n+1)], A000038(n)]` -/
def P11661465643297486333.Spec : Prop :=
  ∀ n, (P11661465643297486333.a n : ℤ) = A182852 (n + 1)

end A182852

/-! ## A182852.P8655261570218327611

`∩[comp[A023503(2*(n+3))], A130091(n+1)]`
-/

namespace A182852.P8655261570218327611
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023503 (2 * (n + 3))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A182852.P8655261570218327611

namespace A182852

/-- `∩[comp[A023503(2*(n+3))], A130091(n+1)]` -/
def P8655261570218327611.Spec : Prop :=
  ∀ n, (P8655261570218327611.a n : ℤ) = A182852 (n + 1)

end A182852

/-!
# A182853: Squarefree composite integers and powers of squarefree composite integers.

The programs for A182853, the canonical program `A182853.P881219690002205176` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182853 has offset 1).

The definition of A182853 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182853.P881219690002205176

`lt[0, A354353(n+1)]+1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A182853

/-- `lt[0, A354353(n+1)]+1` -/
def P881219690002205176.Spec : Prop :=
  ∀ n, (P881219690002205176.a n : ℤ) = A182853 (n + 1)

theorem P881219690002205176.correct : P881219690002205176.Spec := by
  intro n
  simp only [A182853, Nat.add_sub_cancel]

end A182853

/-! ## A182853.P3831241654186447456

`eq[1, A354353(1+n)]+1`
-/

namespace A182853.P3831241654186447456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354353 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182853.P3831241654186447456

namespace A182853

/-- `eq[1, A354353(1+n)]+1` -/
def P3831241654186447456.Spec : Prop :=
  ∀ n, (P3831241654186447456.a n : ℤ) = A182853 (n + 1)

end A182853

/-! ## A182853.P1478734822783597668

`eq[2, A329747(1+n)]+1`
-/

namespace A182853.P1478734822783597668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329747 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182853.P1478734822783597668

namespace A182853

/-- `eq[2, A329747(1+n)]+1` -/
def P1478734822783597668.Spec : Prop :=
  ∀ n, (P1478734822783597668.a n : ℤ) = A182853 (n + 1)

end A182853

/-! ## A182853.P16418444639298805297

`eq[3, A323014(1+n)]+1`
-/

namespace A182853.P16418444639298805297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182853.P16418444639298805297

namespace A182853

/-- `eq[3, A323014(1+n)]+1` -/
def P16418444639298805297.Spec : Prop :=
  ∀ n, (P16418444639298805297.a n : ℤ) = A182853 (n + 1)

end A182853

/-! ## A182853.P13373952096678778040

`filter[A344180(n), A354353(#)]`
-/

namespace A182853.P13373952096678778040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P13373952096678778040

namespace A182853

/-- `filter[A344180(n), A354353(#)]` -/
def P13373952096678778040.Spec : Prop :=
  ∀ n, P13373952096678778040.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P2670004091452370089

`filter[A067340(n+2), A354353(#)]`
-/

namespace A182853.P2670004091452370089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067340 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P2670004091452370089

namespace A182853

/-- `filter[A067340(n+2), A354353(#)]` -/
def P2670004091452370089.Spec : Prop :=
  ∀ n, P2670004091452370089.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P10851061665916075531

`eq[2, A304455(1+n)]+1`
-/

namespace A182853.P10851061665916075531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182853.P10851061665916075531

namespace A182853

/-- `eq[2, A304455(1+n)]+1` -/
def P10851061665916075531.Spec : Prop :=
  ∀ n, (P10851061665916075531.a n : ℤ) = A182853 (n + 1)

end A182853

/-! ## A182853.P2316053039931488151

`filter[A002808(n+1), A354353(#)]`
-/

namespace A182853.P2316053039931488151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P2316053039931488151

namespace A182853

/-- `filter[A002808(n+1), A354353(#)]` -/
def P2316053039931488151.Spec : Prop :=
  ∀ n, P2316053039931488151.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P9654274879178574974

`filter[A018252(n+1), A354353(#)]`
-/

namespace A182853.P9654274879178574974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P9654274879178574974

namespace A182853

/-- `filter[A018252(n+1), A354353(#)]` -/
def P9654274879178574974.Spec : Prop :=
  ∀ n, P9654274879178574974.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P756708757638290977

`filter[A230766(n+1), A354353(#)]`
-/

namespace A182853.P756708757638290977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P756708757638290977

namespace A182853

/-- `filter[A230766(n+1), A354353(#)]` -/
def P756708757638290977.Spec : Prop :=
  ∀ n, P756708757638290977.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P3817430773566585873

`filter[A062770(n+1), A354353(#)]`
-/

namespace A182853.P3817430773566585873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062770 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P3817430773566585873

namespace A182853

/-- `filter[A062770(n+1), A354353(#)]` -/
def P3817430773566585873.Spec : Prop :=
  ∀ n, P3817430773566585873.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P8540262400899148719

`∩[A062770(n+1), A097318(n+1)]`
-/

namespace A182853.P8540262400899148719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182853.P8540262400899148719

namespace A182853

/-- `∩[A062770(n+1), A097318(n+1)]` -/
def P8540262400899148719.Spec : Prop :=
  ∀ n, (P8540262400899148719.a n : ℤ) = A182853 (n + 1)

end A182853

/-! ## A182853.P17566075015600501056

`filter[A072774(n+1), A354353(#)]`
-/

namespace A182853.P17566075015600501056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P17566075015600501056

namespace A182853

/-- `filter[A072774(n+1), A354353(#)]` -/
def P17566075015600501056.Spec : Prop :=
  ∀ n, P17566075015600501056.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P15307489919326894977

`∩[A072774(n+1), A097318(n+1)]`
-/

namespace A182853.P15307489919326894977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182853.P15307489919326894977

namespace A182853

/-- `∩[A072774(n+1), A097318(n+1)]` -/
def P15307489919326894977.Spec : Prop :=
  ∀ n, (P15307489919326894977.a n : ℤ) = A182853 (n + 1)

end A182853

/-! ## A182853.P12498464301065964942

`filter[A304449(n+1), A354353(#)]`
-/

namespace A182853.P12498464301065964942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P12498464301065964942

namespace A182853

/-- `filter[A304449(n+1), A354353(#)]` -/
def P12498464301065964942.Spec : Prop :=
  ∀ n, P12498464301065964942.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P3957148332538786912

`filter[A317101(n+1), A354353(#)]`
-/

namespace A182853.P3957148332538786912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P3957148332538786912

namespace A182853

/-- `filter[A317101(n+1), A354353(#)]` -/
def P3957148332538786912.Spec : Prop :=
  ∀ n, P3957148332538786912.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P13007615576891975910

`filter[A393924(n+1), A354353(#)]`
-/

namespace A182853.P13007615576891975910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P13007615576891975910

namespace A182853

/-- `filter[A393924(n+1), A354353(#)]` -/
def P13007615576891975910.Spec : Prop :=
  ∀ n, P13007615576891975910.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P12063631436374626376

`filter[A304678(n+2), A354353(#)]`
-/

namespace A182853.P12063631436374626376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304678 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P12063631436374626376

namespace A182853

/-- `filter[A304678(n+2), A354353(#)]` -/
def P12063631436374626376.Spec : Prop :=
  ∀ n, P12063631436374626376.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P483396549296949819

`filter[A242414(n+1), A354353(#)]`
-/

namespace A182853.P483396549296949819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242414 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P483396549296949819

namespace A182853

/-- `filter[A242414(n+1), A354353(#)]` -/
def P483396549296949819.Spec : Prop :=
  ∀ n, P483396549296949819.a n = A182853 (n + 1)

end A182853

/-! ## A182853.P9432795254079340902

`filter[A389499(n+1), A354353(#)]`
-/

namespace A182853.P9432795254079340902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A182853.P9432795254079340902

namespace A182853

/-- `filter[A389499(n+1), A354353(#)]` -/
def P9432795254079340902.Spec : Prop :=
  ∀ n, P9432795254079340902.a n = A182853 (n + 1)

end A182853

/-!
# A182854: Integers whose prime signature a) contains at least two distinct numbers, and b) contains no number that occurs less often than any other number.

The programs for A182854, the canonical program `A182854.P8082594185951252016` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182854 has offset 1).

The definition of A182854 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7046 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182854.P8082594185951252016

`eq[4, A323014(1+n)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A182854

/-- `eq[4, A323014(1+n)]+1` -/
def P8082594185951252016.Spec : Prop :=
  ∀ n, (P8082594185951252016.a n : ℤ) = A182854 (n + 1)

theorem P8082594185951252016.correct : P8082594185951252016.Spec := by
  intro n
  simp only [A182854, Nat.add_sub_cancel]

end A182854

/-! ## A182854.P14394036522014729648

`record[A059404(n+1)/A323022(A059404(n+1))]`
-/

namespace A182854.P14394036522014729648
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059404 (n + 1) : ℚ) / (A323022 (A059404 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182854.P14394036522014729648

namespace A182854

/-- `record[A059404(n+1)/A323022(A059404(n+1))]` -/
def P14394036522014729648.Spec : Prop :=
  ∀ n, P14394036522014729648.a n = (A182854 (n + 1) : ℚ)

end A182854

/-! ## A182854.P17149931124272524781

`eq[3, A304455(1+n)]+1`
-/

namespace A182854.P17149931124272524781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182854.P17149931124272524781

namespace A182854

/-- `eq[3, A304455(1+n)]+1` -/
def P17149931124272524781.Spec : Prop :=
  ∀ n, (P17149931124272524781.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P17772874173772728578

`eq[4, A182850(n+1)]+1`
-/

namespace A182854.P17772874173772728578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182854.P17772874173772728578

namespace A182854

/-- `eq[4, A182850(n+1)]+1` -/
def P17772874173772728578.Spec : Prop :=
  ∀ n, (P17772874173772728578.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P14539867750245288895

`eq[3, A304455(A028310(n))]`
-/

namespace A182854.P14539867750245288895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P14539867750245288895

namespace A182854

/-- `eq[3, A304455(A028310(n))]` -/
def P14539867750245288895.Spec : Prop :=
  ∀ n, (P14539867750245288895.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P12785127057419782346

`A020725(eq[3, A304455(n+1)])`
-/

namespace A182854.P12785127057419782346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182854.P12785127057419782346

namespace A182854

/-- `A020725(eq[3, A304455(n+1)])` -/
def P12785127057419782346.Spec : Prop :=
  ∀ n, P12785127057419782346.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P9683372281494823976

`A065475(eq[3, A304455(n+1)])`
-/

namespace A182854.P9683372281494823976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182854.P9683372281494823976

namespace A182854

/-- `A065475(eq[3, A304455(n+1)])` -/
def P9683372281494823976.Spec : Prop :=
  ∀ n, P9683372281494823976.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P13611420107548141438

`A153152(eq[3, A304455(n+1)])`
-/

namespace A182854.P13611420107548141438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182854.P13611420107548141438

namespace A182854

/-- `A153152(eq[3, A304455(n+1)])` -/
def P13611420107548141438.Spec : Prop :=
  ∀ n, P13611420107548141438.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P9723635365785996007

`A181569(eq[4, A182850(n+1)])`
-/

namespace A182854.P9723635365785996007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181569 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182854.P9723635365785996007

namespace A182854

/-- `A181569(eq[4, A182850(n+1)])` -/
def P9723635365785996007.Spec : Prop :=
  ∀ n, P9723635365785996007.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P14711233097602034625

`eq[3, A304455(A000038(n)+n)]`
-/

namespace A182854.P14711233097602034625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P14711233097602034625

namespace A182854

/-- `eq[3, A304455(A000038(n)+n)]` -/
def P14711233097602034625.Spec : Prop :=
  ∀ n, (P14711233097602034625.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P17801731689398057595

`eq[4, A182850(A000007(n)+n)]`
-/

namespace A182854.P17801731689398057595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P17801731689398057595

namespace A182854

/-- `eq[4, A182850(A000007(n)+n)]` -/
def P17801731689398057595.Spec : Prop :=
  ∀ n, (P17801731689398057595.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P4536548314329353682

`eq[4, A182850(A000038(n)+n)]`
-/

namespace A182854.P4536548314329353682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P4536548314329353682

namespace A182854

/-- `eq[4, A182850(A000038(n)+n)]` -/
def P4536548314329353682.Spec : Prop :=
  ∀ n, (P4536548314329353682.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P9082447595085296931

`eq[4, A182850(or(n, A000038(n)))]`
-/

namespace A182854.P9082447595085296931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (Int.lor (n : ℤ) (A000038 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P9082447595085296931

namespace A182854

/-- `eq[4, A182850(or(n, A000038(n)))]` -/
def P9082447595085296931.Spec : Prop :=
  ∀ n, (P9082447595085296931.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P2526420554572081622

`eq[3, A304455(A138153(n+1))]`
-/

namespace A182854.P2526420554572081622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (A138153 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P2526420554572081622

namespace A182854

/-- `eq[3, A304455(A138153(n+1))]` -/
def P2526420554572081622.Spec : Prop :=
  ∀ n, (P2526420554572081622.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P4599508488887012800

`eq[4, A182850(A123108(2*n))]`
-/

namespace A182854.P4599508488887012800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182854.P4599508488887012800

namespace A182854

/-- `eq[4, A182850(A123108(2*n))]` -/
def P4599508488887012800.Spec : Prop :=
  ∀ n, (P4599508488887012800.a n : ℤ) = A182854 (n + 1)

end A182854

/-! ## A182854.P1053807730844788486

`A177425(n+1)%A041746(n)`
-/

namespace A182854.P1053807730844788486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A177425 (n + 1)) (A041746 n)

end

end A182854.P1053807730844788486

namespace A182854

/-- `A177425(n+1)%A041746(n)` -/
def P1053807730844788486.Spec : Prop :=
  ∀ n, P1053807730844788486.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P17439168413438671450

`A177425(n+1)%A033652(n)`
-/

namespace A182854.P17439168413438671450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A177425 (n + 1)) (A033652 n)

end

end A182854.P17439168413438671450

namespace A182854

/-- `A177425(n+1)%A033652(n)` -/
def P17439168413438671450.Spec : Prop :=
  ∀ n, P17439168413438671450.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P10999285716319615783

`A177425(n+1)%A006960(n)`
-/

namespace A182854.P10999285716319615783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A177425 (n + 1)) (A006960 n)

end

end A182854.P10999285716319615783

namespace A182854

/-- `A177425(n+1)%A006960(n)` -/
def P10999285716319615783.Spec : Prop :=
  ∀ n, P10999285716319615783.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P7552195371435878109

`A177425(n+1)%A003539(n)`
-/

namespace A182854.P7552195371435878109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A177425 (n + 1)) (A003539 n)

end

end A182854.P7552195371435878109

namespace A182854

/-- `A177425(n+1)%A003539(n)` -/
def P7552195371435878109.Spec : Prop :=
  ∀ n, P7552195371435878109.a n = A182854 (n + 1)

end A182854

/-! ## A182854.P1424491306080950608

`and(A177425(n+1), A206372(n))`
-/

namespace A182854.P1424491306080950608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A177425 (n + 1)) (A206372 n)

end

end A182854.P1424491306080950608

namespace A182854

/-- `and(A177425(n+1), A206372(n))` -/
def P1424491306080950608.Spec : Prop :=
  ∀ n, P1424491306080950608.a n = A182854 (n + 1)

end A182854

/-!
# A182855: Numbers that require exactly five iterations to reach a fixed point under the x -> A181819(x) map.

The programs for A182855, the canonical program `A182855.P17254477135155792019` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182855 has offset 1).

The definition of A182855 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2598 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182855.P17254477135155792019

`∩[A059404(n+1), A182851(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A182855

/-- `∩[A059404(n+1), A182851(n+1)]` -/
def P17254477135155792019.Spec : Prop :=
  ∀ n, (P17254477135155792019.a n : ℤ) = A182855 (n + 1)

theorem P17254477135155792019.correct : P17254477135155792019.Spec := by
  intro n
  simp only [A182855, Nat.add_sub_cancel]

end A182855

/-! ## A182855.P4654481535910989354

`∩[A182851(n+1), A323055(n+1)]`
-/

namespace A182855.P4654481535910989354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182855.P4654481535910989354

namespace A182855

/-- `∩[A182851(n+1), A323055(n+1)]` -/
def P4654481535910989354.Spec : Prop :=
  ∀ n, (P4654481535910989354.a n : ℤ) = A182855 (n + 1)

end A182855

/-! ## A182855.P8435202100491149768

`eq[5, A182850(n+1)]+1`
-/

namespace A182855.P8435202100491149768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182855.P8435202100491149768

namespace A182855

/-- `eq[5, A182850(n+1)]+1` -/
def P8435202100491149768.Spec : Prop :=
  ∀ n, (P8435202100491149768.a n : ℤ) = A182855 (n + 1)

end A182855

/-! ## A182855.P14212505895360603169

`eq[5, A182850(A028310(n))]`
-/

namespace A182855.P14212505895360603169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182855.P14212505895360603169

namespace A182855

/-- `eq[5, A182850(A028310(n))]` -/
def P14212505895360603169.Spec : Prop :=
  ∀ n, (P14212505895360603169.a n : ℤ) = A182855 (n + 1)

end A182855

/-! ## A182855.P440010771146898137

`A020725(eq[4, A304455(n+1)])`
-/

namespace A182855.P440010771146898137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182855.P440010771146898137

namespace A182855

/-- `A020725(eq[4, A304455(n+1)])` -/
def P440010771146898137.Spec : Prop :=
  ∀ n, P440010771146898137.a n = A182855 (n + 1)

end A182855

/-! ## A182855.P13904505270745185234

`A065475(eq[4, A304455(n+1)])`
-/

namespace A182855.P13904505270745185234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182855.P13904505270745185234

namespace A182855

/-- `A065475(eq[4, A304455(n+1)])` -/
def P13904505270745185234.Spec : Prop :=
  ∀ n, P13904505270745185234.a n = A182855 (n + 1)

end A182855

/-! ## A182855.P8877666740873614164

`A153152(eq[4, A304455(n+1)])`
-/

namespace A182855.P8877666740873614164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182855.P8877666740873614164

namespace A182855

/-- `A153152(eq[4, A304455(n+1)])` -/
def P8877666740873614164.Spec : Prop :=
  ∀ n, P8877666740873614164.a n = A182855 (n + 1)

end A182855

/-! ## A182855.P4830494363885551478

`eq[5, A182850(A233583(n+1))]`
-/

namespace A182855.P4830494363885551478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A182855.P4830494363885551478

namespace A182855

/-- `eq[5, A182850(A233583(n+1))]` -/
def P4830494363885551478.Spec : Prop :=
  ∀ n, (P4830494363885551478.a n : ℤ) = A182855 (n + 1)

end A182855

/-! ## A182855.P7858585224525122083

`A113484(eq[2, A304455(n+1)-2])`
-/

namespace A182855.P7858585224525122083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A182855.P7858585224525122083

namespace A182855

/-- `A113484(eq[2, A304455(n+1)-2])` -/
def P7858585224525122083.Spec : Prop :=
  ∀ n, P7858585224525122083.a n = A182855 (n + 1)

end A182855

/-!
# A182856: a(0) = 1; for n > 0, a(n) = smallest positive integer whose prime signature contains, for k = 1 to n, exactly one positive number appearing exactly k times.

The programs for A182856, there is no canonical definition to state claims against.
-/

/-! ## A182856.P4906346965686472620

`∏[A113511(n)]`
-/

namespace A182856.P4906346965686472620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113511 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A182856.P4906346965686472620

/-! ## A182856.P322014212449423190

`∏[A002110(∑[n])]`
-/

namespace A182856.P322014212449423190
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A182856.P322014212449423190

/-! ## A182856.P1622519858213188886

`∏[A300951(∑[A099992(n+1)])]`
-/

namespace A182856.P1622519858213188886
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099992 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300951 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A182856.P1622519858213188886

/-!
# A182857: Smallest number that requires exactly n iterations to reach a fixed point under the x -> A181819(x) map.

The programs for A182857, the canonical program `A182857.P4693716108842066402` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182857 has offset 0).

The definition of A182857 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182857.P4693716108842066402

`A181821(a(n-1))` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A182857

/-- `A181821(a(n-1))` -/
def P4693716108842066402.Spec : Prop :=
  ∀ n, P4693716108842066402.a n = A182857 n

theorem P4693716108842066402.correct : P4693716108842066402.Spec := by
  intro n
  simp only [A182857]

end A182857

/-! ## A182857.P14803030289899240565

`A325278(n)+char[1]`
-/

namespace A182857.P14803030289899240565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325278 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A182857.P14803030289899240565

namespace A182857

/-- `A325278(n)+char[1]` -/
def P14803030289899240565.Spec : Prop :=
  ∀ n, P14803030289899240565.a n = A182857 n

end A182857

/-! ## A182857.P6068697686918916637

`A339629(n)+A325278(n)`
-/

namespace A182857.P6068697686918916637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339629 n + A325278 n

end

end A182857.P6068697686918916637

namespace A182857

/-- `A339629(n)+A325278(n)` -/
def P6068697686918916637.Spec : Prop :=
  ∀ n, P6068697686918916637.a n = A182857 n

end A182857

/-! ## A182857.P17802812185754795665

`xor(A159075(n)², A325278(n))`
-/

namespace A182857.P17802812185754795665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A159075 n ^ 2) (A325278 n)

end

end A182857.P17802812185754795665

namespace A182857

/-- `xor(A159075(n)², A325278(n))` -/
def P17802812185754795665.Spec : Prop :=
  ∀ n, P17802812185754795665.a n = A182857 n

end A182857

/-! ## A182857.P17869210944262922652

`or(char[A000587(n)], A325278(n))`
-/

namespace A182857.P17869210944262922652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000587 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A325278 n)

end

end A182857.P17869210944262922652

namespace A182857

/-- `or(char[A000587(n)], A325278(n))` -/
def P17869210944262922652.Spec : Prop :=
  ∀ n, P17869210944262922652.a n = A182857 n

end A182857

/-!
# A182858: Irregular table: Row n is the list of positive exponents in the canonical prime factorization of A182857(n), sorted in descending order, or 0 if there are no such exponents.

The programs for A182858, there is no canonical definition to state claims against.
-/

/-! ## A182858.P8605988865440844333

`gcd(comp[A132988(3*(n+1))], A079467(n+1))`
-/

namespace A182858.P8605988865440844333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132988 (3 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (A079467 (n + 1))

end

end A182858.P8605988865440844333

/-! ## A182858.P10819986677763147895

`A284271(eq[A007456(n+1), A213711(n)])`
-/

namespace A182858.P10819986677763147895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007456 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213711 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284271 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A182858.P10819986677763147895

/-! ## A182858.P6318345256165877882

`A139352(8*A289131(n))`
-/

namespace A182858.P6318345256165877882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (8 * A289131 n).toNat

end

end A182858.P6318345256165877882

/-! ## A182858.P14250683525797201079

`A124010(A133551(n)*A178830(2*n+3))`
-/

namespace A182858.P14250683525797201079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A133551 n * A178830 (2 * n + 3)).toNat

end

end A182858.P14250683525797201079

/-! ## A182858.P3393190962680403356

`A001222(eq[A295554(n+1), A330342(n+1)])`
-/

namespace A182858.P3393190962680403356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A182858.P3393190962680403356

/-!
# A182859: Numbers n such that A036459(n) is even.

The programs for A182859, the canonical program `A182859.P11690853257366163876` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182859 has offset 1).

The definition of A182859 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182859.P11690853257366163876

`eq[0, A262684(n+1)]+1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A182859

/-- `eq[0, A262684(n+1)]+1` -/
def P11690853257366163876.Spec : Prop :=
  ∀ n, (P11690853257366163876.a n : ℤ) = A182859 (n + 1)

theorem P11690853257366163876.correct : P11690853257366163876.Spec := by
  intro n
  simp only [A182859, Nat.add_sub_cancel]

end A182859

/-! ## A182859.P395582314761185398

`lt[A262684(1+n), 1]+1`
-/

namespace A182859.P395582314761185398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262684 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A182859.P395582314761185398

namespace A182859

/-- `lt[A262684(1+n), 1]+1` -/
def P395582314761185398.Spec : Prop :=
  ∀ n, (P395582314761185398.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P2070530142627002433

`eq[0, abs(a(A000005(n+1)-1)-4)]+1` with `a(0)=0, a(1)=0`
-/

namespace A182859.P2070530142627002433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  |f2 (A000005 (n + 1) - 1).toNat - 4|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182859.P2070530142627002433

namespace A182859

/-- `eq[0, abs(a(A000005(n+1)-1)-4)]+1` -/
def P2070530142627002433.Spec : Prop :=
  ∀ n, (P2070530142627002433.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P3184424927715997410

`record[n+1-A000217(n*A262684(n+1))]`
-/

namespace A182859.P3184424927715997410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000217 ((n : ℤ) * A262684 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182859.P3184424927715997410

namespace A182859

/-- `record[n+1-A000217(n*A262684(n+1))]` -/
def P3184424927715997410.Spec : Prop :=
  ∀ n, P3184424927715997410.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P3393738034773986421

`comp[A080218(n+1)-1]+1`
-/

namespace A182859.P3393738034773986421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080218 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A182859.P3393738034773986421

namespace A182859

/-- `comp[A080218(n+1)-1]+1` -/
def P3393738034773986421.Spec : Prop :=
  ∀ n, (P3393738034773986421.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P5415948023377928020

`fp[A262685(n+1)]+1`
-/

namespace A182859.P5415948023377928020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262685 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A182859.P5415948023377928020

namespace A182859

/-- `fp[A262685(n+1)]+1` -/
def P5415948023377928020.Spec : Prop :=
  ∀ n, (P5415948023377928020.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P16718771898841176162

`eq[1, A262683(1+n)]+1`
-/

namespace A182859.P16718771898841176162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262683 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A182859.P16718771898841176162

namespace A182859

/-- `eq[1, A262683(1+n)]+1` -/
def P16718771898841176162.Spec : Prop :=
  ∀ n, (P16718771898841176162.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P7201453009881335166

`record[(n+1)*A262683(n+1)]`
-/

namespace A182859.P7201453009881335166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A262683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182859.P7201453009881335166

namespace A182859

/-- `record[(n+1)*A262683(n+1)]` -/
def P7201453009881335166.Spec : Prop :=
  ∀ n, P7201453009881335166.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P2655816046407179621

`lt[A036459(1+n)%2, 1]+1`
-/

namespace A182859.P2655816046407179621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036459 (1 + n)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A182859.P2655816046407179621

namespace A182859

/-- `lt[A036459(1+n)%2, 1]+1` -/
def P2655816046407179621.Spec : Prop :=
  ∀ n, (P2655816046407179621.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P6856094284651294601

`lt[6, 1-a(A032741(n)+1)]` with `a(0)=3, a(1)=22, a(2)=11`
-/

namespace A182859.P6856094284651294601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 22, 11] fun n f2 =>
  1 - f2 (A032741 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A182859.P6856094284651294601

namespace A182859

/-- `lt[6, 1-a(A032741(n)+1)]` -/
def P6856094284651294601.Spec : Prop :=
  ∀ n, (P6856094284651294601.a n : ℤ) = A182859 (n + 1)

end A182859

/-! ## A182859.P712540268765168827

`filter[A089088(n), A262683(#)]`
-/

namespace A182859.P712540268765168827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P712540268765168827

namespace A182859

/-- `filter[A089088(n), A262683(#)]` -/
def P712540268765168827.Spec : Prop :=
  ∀ n, P712540268765168827.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P2447092252810617103

`filter[A065090(n+1), A262683(#)]`
-/

namespace A182859.P2447092252810617103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P2447092252810617103

namespace A182859

/-- `filter[A065090(n+1), A262683(#)]` -/
def P2447092252810617103.Spec : Prop :=
  ∀ n, P2447092252810617103.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P8762938169200850239

`filter[A073899(n+1), A262683(#)]`
-/

namespace A182859.P8762938169200850239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P8762938169200850239

namespace A182859

/-- `filter[A073899(n+1), A262683(#)]` -/
def P8762938169200850239.Spec : Prop :=
  ∀ n, P8762938169200850239.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P15786580148417272385

`filter[A073900(n+1), A262683(#)]`
-/

namespace A182859.P15786580148417272385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P15786580148417272385

namespace A182859

/-- `filter[A073900(n+1), A262683(#)]` -/
def P15786580148417272385.Spec : Prop :=
  ∀ n, P15786580148417272385.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P152948927516184272

`filter[A101513(n+1), A262683(#)]`
-/

namespace A182859.P152948927516184272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P152948927516184272

namespace A182859

/-- `filter[A101513(n+1), A262683(#)]` -/
def P152948927516184272.Spec : Prop :=
  ∀ n, P152948927516184272.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P12301817400553825450

`filter[A133398(n+1), A262683(#)]`
-/

namespace A182859.P12301817400553825450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133398 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P12301817400553825450

namespace A182859

/-- `filter[A133398(n+1), A262683(#)]` -/
def P12301817400553825450.Spec : Prop :=
  ∀ n, P12301817400553825450.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P7694215577985615076

`record[n+1-A027764(n+3)*A262684(n+1)]`
-/

namespace A182859.P7694215577985615076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A027764 (n + 3) * A262684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182859.P7694215577985615076

namespace A182859

/-- `record[n+1-A027764(n+3)*A262684(n+1)]` -/
def P7694215577985615076.Spec : Prop :=
  ∀ n, P7694215577985615076.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P2073580997841397330

`filter[A038459(n+1), A262683(#)]`
-/

namespace A182859.P2073580997841397330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P2073580997841397330

namespace A182859

/-- `filter[A038459(n+1), A262683(#)]` -/
def P2073580997841397330.Spec : Prop :=
  ∀ n, P2073580997841397330.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P18198920067575849075

`filter[A084408(n+1), A262683(#)]`
-/

namespace A182859.P18198920067575849075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084408 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P18198920067575849075

namespace A182859

/-- `filter[A084408(n+1), A262683(#)]` -/
def P18198920067575849075.Spec : Prop :=
  ∀ n, P18198920067575849075.a n = A182859 (n + 1)

end A182859

/-! ## A182859.P384943038870478684

`filter[A073846(n+1), A262683(#)]`
-/

namespace A182859.P384943038870478684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262683 (f1 j).toNat = 1) n)

end

end A182859.P384943038870478684

namespace A182859

/-- `filter[A073846(n+1), A262683(#)]` -/
def P384943038870478684.Spec : Prop :=
  ∀ n, P384943038870478684.a n = A182859 (n + 1)

end A182859

/-!
# A182860: Number of distinct prime signatures represented among the unitary divisors of n.

The programs for A182860, the canonical program `A182860.P11663533043315609787` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182860 has offset 1).

The definition of A182860 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182860.P11663533043315609787

`A000005(A181819(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A182860

/-- `A000005(A181819(n+1))` -/
def P11663533043315609787.Spec : Prop :=
  ∀ n, P11663533043315609787.a n = A182860 (n + 1)

theorem P11663533043315609787.correct : P11663533043315609787.Spec := by
  intro n
  simp only [A182860, Nat.add_sub_cancel]

end A182860

/-! ## A182860.P1868658622446346504

`A064553(A328830(n+1))`
-/

namespace A182860.P1868658622446346504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (A328830 (n + 1)).toNat

end

end A182860.P1868658622446346504

namespace A182860

/-- `A064553(A328830(n+1))` -/
def P1868658622446346504.Spec : Prop :=
  ∀ n, P1868658622446346504.a n = A182860 (n + 1)

end A182860

/-! ## A182860.P14828019529116858499

`∏{e}[A181819(1+n), #+1]`
-/

namespace A182860.P14828019529116858499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A182860.P14828019529116858499

namespace A182860

/-- `∏{e}[A181819(1+n), #+1]` -/
def P14828019529116858499.Spec : Prop :=
  ∀ n, (P14828019529116858499.a n : ℤ) = A182860 (n + 1)

end A182860

/-! ## A182860.P1907534116854354246

`∏{e}[∏{e}[1+n, A000040(#)], #+1]`
-/

namespace A182860.P1907534116854354246
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A000040 (Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A182860.P1907534116854354246

namespace A182860

/-- `∏{e}[∏{e}[1+n, A000040(#)], #+1]` -/
def P1907534116854354246.Spec : Prop :=
  ∀ n, (P1907534116854354246.a n : ℤ) = A182860 (n + 1)

end A182860

/-! ## A182860.P395711650926467915

`∏{e}[∏{e}[n+1, A058853(#)], #+1]`
-/

namespace A182860.P395711650926467915
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A058853 (Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A182860.P395711650926467915

namespace A182860

/-- `∏{e}[∏{e}[n+1, A058853(#)], #+1]` -/
def P395711650926467915.Spec : Prop :=
  ∀ n, (P395711650926467915.a n : ℤ) = A182860 (n + 1)

end A182860

/-! ## A182860.P2377244051146237538

`∏{e}[∏{e}[n+1, A095285(#)], #+1]`
-/

namespace A182860.P2377244051146237538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A095285 (Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A182860.P2377244051146237538

namespace A182860

/-- `∏{e}[∏{e}[n+1, A095285(#)], #+1]` -/
def P2377244051146237538.Spec : Prop :=
  ∀ n, (P2377244051146237538.a n : ℤ) = A182860 (n + 1)

end A182860

/-! ## A182860.P17887238774705945877

`∏{e}[∏{e}[n+1, A008578(#+1)], #+1]`
-/

namespace A182860.P17887238774705945877
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A008578 (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A182860.P17887238774705945877

namespace A182860

/-- `∏{e}[∏{e}[n+1, A008578(#+1)], #+1]` -/
def P17887238774705945877.Spec : Prop :=
  ∀ n, (P17887238774705945877.a n : ℤ) = A182860 (n + 1)

end A182860

/-! ## A182860.P10002519569866520145

`A182861(A101296(n+1))`
-/

namespace A182860.P10002519569866520145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182861 (A101296 (n + 1)).toNat

end

end A182860.P10002519569866520145

namespace A182860

/-- `A182861(A101296(n+1))` -/
def P10002519569866520145.Spec : Prop :=
  ∀ n, P10002519569866520145.a n = A182860 (n + 1)

end A182860

/-! ## A182860.P10588541165972333594

`A032741(A367580(n+1))+1`
-/

namespace A182860.P10588541165972333594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A367580 (n + 1)).toNat + 1

end

end A182860.P10588541165972333594

namespace A182860

/-- `A032741(A367580(n+1))+1` -/
def P10588541165972333594.Spec : Prop :=
  ∀ n, P10588541165972333594.a n = A182860 (n + 1)

end A182860

/-! ## A182860.P16665600488025623405

`∑{d}[A181819(n+1), A057427(#)]`
-/

namespace A182860.P16665600488025623405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A182860.P16665600488025623405

namespace A182860

/-- `∑{d}[A181819(n+1), A057427(#)]` -/
def P16665600488025623405.Spec : Prop :=
  ∀ n, P16665600488025623405.a n = A182860 (n + 1)

end A182860

/-! ## A182860.P4526255937739651817

`(1+A056169(n+1))*a(A003557(n+1)-1)` with `a(0)=1`
-/

namespace A182860.P4526255937739651817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 + A056169 (n + 1)) * a (A003557 (n + 1) - 1).toNat

end

end A182860.P4526255937739651817

namespace A182860

/-- `(1+A056169(n+1))*a(A003557(n+1)-1)` -/
def P4526255937739651817.Spec : Prop :=
  ∀ n, P4526255937739651817.a n = A182860 (n + 1)

end A182860

/-! ## A182860.P5971645928860144250

`A046951(A295879((n+1)²)²)`
-/

namespace A182860.P5971645928860144250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A295879 ((n + 1) ^ 2) ^ 2).toNat

end

end A182860.P5971645928860144250

namespace A182860

/-- `A046951(A295879((n+1)²)²)` -/
def P5971645928860144250.Spec : Prop :=
  ∀ n, P5971645928860144250.a n = A182860 (n + 1)

end A182860

/-! ## A182860.P14726053132633937093

`A064558(A181819(A181819((n+1)*(n+1))))`
-/

namespace A182860.P14726053132633937093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064558 (A181819 (A181819 ((n + 1) * (n + 1))).toNat).toNat

end

end A182860.P14726053132633937093

namespace A182860

/-- `A064558(A181819(A181819((n+1)*(n+1))))` -/
def P14726053132633937093.Spec : Prop :=
  ∀ n, P14726053132633937093.a n = A182860 (n + 1)

end A182860

/-!
# A182861: Number of distinct prime signatures represented among the unitary divisors of A025487(n).

The programs for A182861, there is no canonical definition to state claims against.
-/

/-! ## A182861.P14626672286130457184

`A000005(A181820(n+1))`
-/

namespace A182861.P14626672286130457184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A181820 (n + 1)).toNat

end

end A182861.P14626672286130457184

/-! ## A182861.P15205230647787985383

`∏{e}[A181820(1+n), #+1]`
-/

namespace A182861.P15205230647787985383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181820 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A182861.P15205230647787985383

/-! ## A182861.P12892387120560341746

`∑{d}[A181820(1+n), A057427(#)]`
-/

namespace A182861.P12892387120560341746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181820 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A182861.P12892387120560341746

/-! ## A182861.P4259486767053546385

`A183063(2*A181820(n+1))`
-/

namespace A182861.P4259486767053546385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (2 * A181820 (n + 1)).toNat

end

end A182861.P4259486767053546385

/-! ## A182861.P4838612550196386099

`∑{d}[A181820(n+1), A322585(A181821(#))]`
-/

namespace A182861.P4838612550196386099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181820 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A322585 (A181821 d).toNat

end

end A182861.P4838612550196386099

/-! ## A182861.P12333571699066238419

`A336315(A181815(n+1))`
-/

namespace A182861.P12333571699066238419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336315 (A181815 (n + 1)).toNat

end

end A182861.P12333571699066238419

/-! ## A182861.P15109217594034776517

`A182860(A025487(n+1))`
-/

namespace A182861.P15109217594034776517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182860 (A025487 (n + 1)).toNat

end

end A182861.P15109217594034776517

/-!
# A182862: Numbers k that set a record for the number of distinct prime signatures represented among their unitary divisors.

The programs for A182862, there is no canonical definition to state claims against.
-/

/-! ## A182862.P2939296849308095605

`filter[A182863(n+1), A322586(#)]`
-/

namespace A182862.P2939296849308095605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182863 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A182862.P2939296849308095605

/-! ## A182862.P14894481997180548377

`filter[A367585(n+1), A322586(#)]`
-/

namespace A182862.P14894481997180548377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A182862.P14894481997180548377

/-! ## A182862.P12799537045885593815

`∩[A019505(n+1), A129912(n+1)]`
-/

namespace A182862.P12799537045885593815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129912 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182862.P12799537045885593815

/-! ## A182862.P3509759831580714290

`∩[A019505(n+1), A182863(n+1)]`
-/

namespace A182862.P3509759831580714290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182862.P3509759831580714290

/-!
# A182863: Members m of A025487 such that, if k appears in m's prime signature, k-1 appears at least as often as k (for any integer k > 1).

The programs for A182863, there is no canonical definition to state claims against.
-/

/-! ## A182863.P7805736353899005948

`record[A025487(n+1)*A322585(A181820(n+1))]`
-/

namespace A182863.P7805736353899005948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1) * A322585 (A181820 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182863.P7805736353899005948

/-! ## A182863.P17673324125827992667

`filter[A367585(n+1), A322585(#)]`
-/

namespace A182863.P17673324125827992667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A182863.P17673324125827992667

/-! ## A182863.P9408240413852291126

`filter[A367861(n+1), A322585(#)]`
-/

namespace A182863.P9408240413852291126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A182863.P9408240413852291126

/-! ## A182863.P17296650535828374856

`∩[A025487(n+1), A367585(n+1)]`
-/

namespace A182863.P17296650535828374856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182863.P17296650535828374856

/-! ## A182863.P1353589019295032377

`∩[A025487(n+1), A367861(n+1)]`
-/

namespace A182863.P1353589019295032377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367861 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A182863.P1353589019295032377

/-!
# A182864: a(n) is the smallest number such that a(n)^2 +1 = (a(n-1)^2 + 1)*q(n) where a(0)=0 and q(n) is a sequence of increasing prime numbers.

The programs for A182864, there is no canonical definition to state claims against.
-/

/-! ## A182864.P5328663468045295637

`A382119(n+2)-3`
-/

namespace A182864.P5328663468045295637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382119 (n + 2) - 3

end

end A182864.P5328663468045295637

/-!
# A182865: Minimal number of quadratic residues: a(n) is the least integer m such that any nonzero square is congruent (mod n) to one of the squares from 1 to m^2.

The programs for A182865, there is no canonical definition to state claims against.
-/

/-! ## A182865.P7642269662847711825

`A000120(A055094(n+1))+1-Δ[A165918(n+1)]`
-/

namespace A182865.P7642269662847711825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A055094 (n + 1)).toNat + 1 - (f1 (n + 1) - f1 n)

end

end A182865.P7642269662847711825

/-! ## A182865.P17515769985275142231

`A026741(A026741(n)+1)-A102683(A011782(n))`
-/

namespace A182865.P17515769985275142231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A026741 n + 1).toNat - A102683 (A011782 n).toNat

end

end A182865.P17515769985275142231

/-! ## A182865.P14906301843606413510

`A162520(A132724(n+2))`
-/

namespace A182865.P14906301843606413510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162520 (A132724 (n + 2)).toNat

end

end A182865.P14906301843606413510

/-! ## A182865.P18148348998259654107

`A265337(A055094(n+2))`
-/

namespace A182865.P18148348998259654107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265337 (A055094 (n + 2)).toNat

end

end A182865.P18148348998259654107

/-! ## A182865.P3984717887933404968

`A007895(A146316(n+1)+A000225(n))`
-/

namespace A182865.P3984717887933404968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A146316 (n + 1) + A000225 n).toNat

end

end A182865.P3984717887933404968

/-!
# A182866: Number of edges in the n^2 X n^2 Sudoku graph.

The programs for A182866, the canonical program `A182866.P11416378877171980773` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182866 has offset 1).

The definition of A182866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182866.P11416378877171980773

`ogf((56x+418x^2+498x^3+106x^4+2x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182866

/-- `ogf((56x+418x^2+498x^3+106x^4+2x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P11416378877171980773.Spec : Prop :=
  ∀ n, P11416378877171980773.a n = A182866 (n + 1)

theorem P11416378877171980773.correct : P11416378877171980773.Spec := by
  intro n
  simp only [A182866, Nat.add_sub_cancel]

end A182866

/-! ## A182866.P2714365139910288245

`n*∑[3*n+2]*(n+1)^3`
-/

namespace A182866.P2714365139910288245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * ((∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1) ^ 3)

end

end A182866.P2714365139910288245

namespace A182866

/-- `n*∑[3*n+2]*(n+1)^3` -/
def P2714365139910288245.Spec : Prop :=
  ∀ n, (P2714365139910288245.a n : ℤ) = A182866 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2714365139910288245.correct : P2714365139910288245.Spec := by
  sequence_tactic Tactics.generating_function [A182866] [A182866.P2714365139910288245.f1, A182866.P2714365139910288245.a, A182866.P11416378877171980773.a] [] {numerator := [0, 56, 418, 498, 106, 2], denominator := [1, -7, 21, -35, 35, -21, 7, -1], expansion := "canonical", features := ["sum"]}

end A182866

/-! ## A182866.P6256531208059278395

`(1+n)^4*A140676(n)/2`
-/

namespace A182866.P6256531208059278395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((1 + n) ^ 4 : ℤ) * A140676 n : ℚ) / 2

end

end A182866.P6256531208059278395

namespace A182866

/-- `(1+n)^4*A140676(n)/2` -/
def P6256531208059278395.Spec : Prop :=
  ∀ n, P6256531208059278395.a n = (A182866 (n + 1) : ℚ)

end A182866

/-! ## A182866.P3717534514031775212

`∑[A062725(n)]/(n+1)^-3`
-/

namespace A182866.P3717534514031775212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062725 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ) ^ (-3 : ℤ)

end

end A182866.P3717534514031775212

namespace A182866

/-- `∑[A062725(n)]/(n+1)^-3` -/
def P3717534514031775212.Spec : Prop :=
  ∀ n, P3717534514031775212.a n = (A182866 (n + 1) : ℚ)

end A182866

/-! ## A182866.P2016660414336280343

`A106318(n+1)-A163274(n+1)`
-/

namespace A182866.P2016660414336280343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106318 (n + 1) - A163274 (n + 1)

end

end A182866.P2016660414336280343

namespace A182866

/-- `A106318(n+1)-A163274(n+1)` -/
def P2016660414336280343.Spec : Prop :=
  ∀ n, P2016660414336280343.a n = A182866 (n + 1)

end A182866

/-! ## A182866.P8807209223279322913

`A085539(n+1)+A136038(n+1)/2`
-/

namespace A182866.P8807209223279322913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085539 (n + 1) : ℚ) + (A136038 (n + 1) : ℚ) / 2

end

end A182866.P8807209223279322913

namespace A182866

/-- `A085539(n+1)+A136038(n+1)/2` -/
def P8807209223279322913.Spec : Prop :=
  ∀ n, P8807209223279322913.a n = (A182866 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8807209223279322913.correct : P8807209223279322913.Spec := by
  sequence_tactic Tactics.common_recurrence [A182866] [A182866.P8807209223279322913.a, A182866.P11416378877171980773.a] [A085539, A085539.P6868478279782211526.a, A136038, A136038.P15305248472403964533.a] {expansion := "canonical", numerator := [0, 56, 418, 498, 106, 2], denominator := [1, -7, 21, -35, 35, -21, 7, -1], common := [1, -7, 21, -35, 35, -21, 7, -1], part := [1, -7, 21, -35, 35, -21, 7, -1], cofactor := [1], base := 7, partial_sum := 0, terms := []}

end A182866

/-!
# A182867: Triangle read by rows: row n gives coefficients in expansion of Product_{i=1..n} (x - (2i)^2), highest powers first.

The programs for A182867, there is no canonical definition to state claims against.
-/

/-! ## A182867.P3526121248324195695

`T(n-1,k)-2*2*row(n)*row(n)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A182867.P3526121248324195695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - 2 * ((2 * SequenceMachineLib.triRow n * SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUpLeft a n)

end

end A182867.P3526121248324195695

/-! ## A182867.P1256206969950246108

`A059268(n)²*A204579(A038722(n+1))`
-/

namespace A182867.P1256206969950246108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n ^ 2 * A204579 (A038722 (n + 1)).toNat

end

end A182867.P1256206969950246108

/-! ## A182867.P7317270570878247354

`A059268(n)²*A204579(A061579(n)+1)`
-/

namespace A182867.P7317270570878247354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n ^ 2 * A204579 (A061579 n + 1).toNat

end

end A182867.P7317270570878247354

/-! ## A182867.P2702670986165664045

`A182971(C(comp[∑[n]]-n, 2)+n-1)`
-/

namespace A182867.P2702670986165664045
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182971 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + n - 1)

end

end A182867.P2702670986165664045

/-!
# A182868: a(n) = -1 + n + 4*n^2.

The programs for A182868, the canonical program `A182868.P7978343847695056203` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182868 has offset 0).

The definition of A182868 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-1+n+4*n²` (program `A182868.P7978343847695056203`, by `A182868.P7978343847695056203.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A182868.P10055171192836469059

`4*n²+n-1`
-/

namespace A182868.P10055171192836469059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n ^ 2 + n : ℤ) - 1

end

end A182868.P10055171192836469059

namespace A182868

/-- `4*n²+n-1` -/
def P10055171192836469059.Spec : Prop :=
  ∀ n, P10055171192836469059.a n = A182868 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10055171192836469059.correct : P10055171192836469059.Spec := by
  sequence_tactic Tactics.unfold_ring [A182868] [A182868.P10055171192836469059.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P7978343847695056203

`-1+n+4*n²`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182868

/-- `-1+n+4*n²` -/
def P7978343847695056203.Spec : Prop :=
  ∀ n, P7978343847695056203.a n = A182868 n

theorem P7978343847695056203.correct : P7978343847695056203.Spec := by
  intro n
  simp only [A182868]

end A182868

/-! ## A182868.P8135193831569077075

`ogf((-1+7x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A182868.P8135193831569077075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 7, 2] [1, -3, 3, -1] n

end

end A182868.P8135193831569077075

namespace A182868

/-- `ogf((-1+7x+2x^2)/(1-3x+3x^2-x^3))` -/
def P8135193831569077075.Spec : Prop :=
  ∀ n, P8135193831569077075.a n = A182868 n

/-- Found by the tactic `generating_function`. -/
theorem P8135193831569077075.correct : P8135193831569077075.Spec := by
  sequence_tactic Tactics.generating_function [A182868] [A182868.P8135193831569077075.a, A182868.P7978343847695056203.a] [] {numerator := [-1, 7, 2], denominator := [1, -3, 3, -1], expansion := "program", features := []}

end A182868

/-! ## A182868.P4552325732082589307

`a(n-1)-3+8*n` with `a(0)=-1`
-/

namespace A182868.P4552325732082589307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  a (n - 1) - 3 + (8 * n : ℤ)

end

end A182868.P4552325732082589307

namespace A182868

/-- `a(n-1)-3+8*n` -/
def P4552325732082589307.Spec : Prop :=
  ∀ n, P4552325732082589307.a n = A182868 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4552325732082589307.correct : P4552325732082589307.Spec := by
  sequence_tactic Tactics.induction_first_order [A182868] [A182868.P4552325732082589307.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P7295917464498331826

`A176126(4*n)`
-/

namespace A182868.P7295917464498331826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176126 (4 * n)

end

end A182868.P7295917464498331826

namespace A182868

/-- `A176126(4*n)` -/
def P7295917464498331826.Spec : Prop :=
  ∀ n, P7295917464498331826.a n = A182868 n

end A182868

/-! ## A182868.P12504079727337650750

`∑[8+a(n-1)]` with `a(0)=-1, a(1)=5`
-/

namespace A182868.P12504079727337650750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 5] fun n f1 =>
  8 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182868.P12504079727337650750

namespace A182868

/-- `∑[8+a(n-1)]` -/
def P12504079727337650750.Spec : Prop :=
  ∀ n, P12504079727337650750.a n = A182868 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12504079727337650750.correct : P12504079727337650750.Spec := by
  sequence_tactic Tactics.offset_window_closers [A182868] [A182868.P12504079727337650750.f1, A182868.P12504079727337650750.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P14573863687953661593

`∑[ogf((-1+7x+2x^2)/(1-2x+x^2))]`
-/

namespace A182868.P14573863687953661593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 7, 2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182868.P14573863687953661593

namespace A182868

/-- `∑[ogf((-1+7x+2x^2)/(1-2x+x^2))]` -/
def P14573863687953661593.Spec : Prop :=
  ∀ n, P14573863687953661593.a n = A182868 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14573863687953661593.correct : P14573863687953661593.Spec := by
  sequence_tactic Tactics.offset_window_closers [A182868] [A182868.P14573863687953661593.f1, A182868.P14573863687953661593.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P17682595675400079521

`2-∑[a(n-1)-8]` with `a(0)=3`
-/

namespace A182868.P17682595675400079521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182868.P17682595675400079521

namespace A182868

/-- `2-∑[a(n-1)-8]` -/
def P17682595675400079521.Spec : Prop :=
  ∀ n, P17682595675400079521.a n = A182868 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17682595675400079521.correct : P17682595675400079521.Spec := by
  sequence_tactic Tactics.offset_window_closers [A182868] [A182868.P17682595675400079521.f1, A182868.P17682595675400079521.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P18218196980432484323

`∑[ceil(4/acot(2*n))-4]`
-/

namespace A182868.P18218196980432484323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈4 / SequenceMachineLib.acot (2 * n : ℝ)⌉ - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182868.P18218196980432484323

namespace A182868

/-- `∑[ceil(4/acot(2*n))-4]` -/
def P18218196980432484323.Spec : Prop :=
  ∀ n, P18218196980432484323.a n = A182868 n

end A182868

/-! ## A182868.P3285854122737584353

`(C(4*n+1, 2)-2)/2`
-/

namespace A182868.P3285854122737584353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (4 * n + 1) 2 : ℤ) - 2 : ℚ) / 2

end

end A182868.P3285854122737584353

namespace A182868

/-- `(C(4*n+1, 2)-2)/2` -/
def P3285854122737584353.Spec : Prop :=
  ∀ n, P3285854122737584353.a n = (A182868 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3285854122737584353.correct : P3285854122737584353.Spec := by
  sequence_tactic Tactics.unfold_references [A182868] [A182868.P3285854122737584353.a, A182868.P7978343847695056203.a] [] {features := ["choose"]}

end A182868

/-! ## A182868.P1322736276591866241

`floor(2*n/acot(2*n)+n-1)`
-/

namespace A182868.P1322736276591866241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℝ) / SequenceMachineLib.acot (2 * n : ℝ) + ((n : ℤ) - 1 : ℝ)⌋

end

end A182868.P1322736276591866241

namespace A182868

/-- `floor(2*n/acot(2*n)+n-1)` -/
def P1322736276591866241.Spec : Prop :=
  ∀ n, P1322736276591866241.a n = A182868 n

end A182868

/-! ## A182868.P7404929207551421054

`round(2*n/acot(2*n)+n-1)`
-/

namespace A182868.P7404929207551421054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n : ℝ) / SequenceMachineLib.acot (2 * n : ℝ) + ((n : ℤ) - 1 : ℝ))

end

end A182868.P7404929207551421054

namespace A182868

/-- `round(2*n/acot(2*n)+n-1)` -/
def P7404929207551421054.Spec : Prop :=
  ∀ n, P7404929207551421054.a n = A182868 n

end A182868

/-! ## A182868.P17946235844136897517

`-(1-lcm(2*n+1, 2*n)+n)`
-/

namespace A182868.P17946235844136897517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(1 - (Nat.lcm (2 * n + 1) (2 * n) : ℤ) + (n : ℤ))

end

end A182868.P17946235844136897517

namespace A182868

/-- `-(1-lcm(2*n+1, 2*n)+n)` -/
def P17946235844136897517.Spec : Prop :=
  ∀ n, P17946235844136897517.a n = A182868 n

end A182868

/-! ## A182868.P8394215954991304777

`ceil((2*n+1)/acot(2*n)-(n+2))`
-/

namespace A182868.P8394215954991304777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n + 1 : ℝ) / SequenceMachineLib.acot (2 * n : ℝ) - (n + 2 : ℝ)⌉

end

end A182868.P8394215954991304777

namespace A182868

/-- `ceil((2*n+1)/acot(2*n)-(n+2))` -/
def P8394215954991304777.Spec : Prop :=
  ∀ n, P8394215954991304777.a n = A182868 n

end A182868

/-! ## A182868.P6206358227557650137

`floor(2*(cot(2)+n²)+n*(2*n+1))`
-/

namespace A182868.P6206358227557650137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.cot (2 : ℝ) + (n ^ 2 : ℝ)) + (n * (2 * n + 1) : ℝ)⌋

end

end A182868.P6206358227557650137

namespace A182868

/-- `floor(2*(cot(2)+n²)+n*(2*n+1))` -/
def P6206358227557650137.Spec : Prop :=
  ∀ n, P6206358227557650137.a n = A182868 n

end A182868

/-! ## A182868.P16444003388157725768

`((2*n+1)*2*n-(n+1))*gcd(n, n+1)`
-/

namespace A182868.P16444003388157725768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) * (2 * n) : ℤ) - (n + 1 : ℤ)) * (Nat.gcd n (n + 1) : ℤ)

end

end A182868.P16444003388157725768

namespace A182868

/-- `((2*n+1)*2*n-(n+1))*gcd(n, n+1)` -/
def P16444003388157725768.Spec : Prop :=
  ∀ n, P16444003388157725768.a n = A182868 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P16444003388157725768.correct : P16444003388157725768.Spec := by
  sequence_tactic Tactics.unfold_norm_num [A182868] [A182868.P16444003388157725768.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P7517831398928379739

`((2*n+1)*2*n-(n+1))*and(1, 2*n+1)`
-/

namespace A182868.P7517831398928379739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) * (2 * n) : ℤ) - (n + 1 : ℤ)) * (Nat.land 1 (2 * n + 1) : ℤ)

end

end A182868.P7517831398928379739

namespace A182868

/-- `((2*n+1)*2*n-(n+1))*and(1, 2*n+1)` -/
def P7517831398928379739.Spec : Prop :=
  ∀ n, P7517831398928379739.a n = A182868 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P7517831398928379739.correct : P7517831398928379739.Spec := by
  sequence_tactic Tactics.unfold_norm_num [A182868] [A182868.P7517831398928379739.a, A182868.P7978343847695056203.a] []

end A182868

/-! ## A182868.P261785695266160151

`∑[A133655(n)-2]`
-/

namespace A182868.P261785695266160151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133655 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182868.P261785695266160151

namespace A182868

/-- `∑[A133655(n)-2]` -/
def P261785695266160151.Spec : Prop :=
  ∀ n, P261785695266160151.a n = A182868 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P261785695266160151.correct : P261785695266160151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A182868] [A182868.P261785695266160151.f1, A182868.P261785695266160151.a, A182868.P7978343847695056203.a] [A133655, A133655.P16157980947143542687.a]

end A182868

/-! ## A182868.P1436618367023679897

`(A033566(n)-1)/2`
-/

namespace A182868.P1436618367023679897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033566 n - 1 : ℚ) / 2

end

end A182868.P1436618367023679897

namespace A182868

/-- `(A033566(n)-1)/2` -/
def P1436618367023679897.Spec : Prop :=
  ∀ n, P1436618367023679897.a n = (A182868 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1436618367023679897.correct : P1436618367023679897.Spec := by
  sequence_tactic Tactics.unfold_references [A182868] [A182868.P1436618367023679897.a, A182868.P7978343847695056203.a] [A033566, A033566.P726618908899133796.a] {features := []}

end A182868

/-! ## A182868.P3119025665573520885

`(A033585(n)-2)/2`
-/

namespace A182868.P3119025665573520885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033585 n - 2 : ℚ) / 2

end

end A182868.P3119025665573520885

namespace A182868

/-- `(A033585(n)-2)/2` -/
def P3119025665573520885.Spec : Prop :=
  ∀ n, P3119025665573520885.a n = (A182868 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3119025665573520885.correct : P3119025665573520885.Spec := by
  sequence_tactic Tactics.unfold_references [A182868] [A182868.P3119025665573520885.a, A182868.P7978343847695056203.a] [A033585, A033585.P9867637388797284521.a] {features := []}

end A182868

/-!
# A182869: Joint-rank array of prime powers: prime(i)^j, i>=1, j>=1, read by antidiagonals.

The programs for A182869, there is no canonical definition to state claims against.
-/

/-! ## A182869.P14354615379129552498

`A025528(A182944(n+1))`
-/

namespace A182869.P14354615379129552498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (A182944 (n + 1)).toNat

end

end A182869.P14354615379129552498

/-!
# A182870: Joint-rank array of odd prime powers: prime(i+1)^j, i>=1, j>=1, read by antidiagonals.

The programs for A182870, there is no canonical definition to state claims against.
-/

/-! ## A182870.P5933723833339363934

`A327247(A182946(n+1))`
-/

namespace A182870.P5933723833339363934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327247 (A182946 (n + 1)).toNat

end

end A182870.P5933723833339363934

/-!
# A182873: First differences of the Ramanujan primes, A104272.

The programs for A182873, there is no canonical definition to state claims against.
-/

/-! ## A182873.P16813145094365830734

`A080360(n+1)+1-A104272(n+1)`
-/

namespace A182873.P16813145094365830734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080360 (n + 1) + (1 - A104272 (n + 1))

end

end A182873.P16813145094365830734

/-! ## A182873.P3651963336482979460

`Δ[A104272(1+n)]`
-/

namespace A182873.P3651963336482979460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P3651963336482979460

/-! ## A182873.P10206289685810668951

`A104272(n+2)-A104272(n+1)`
-/

namespace A182873.P10206289685810668951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 2) - A104272 (n + 1)

end

end A182873.P10206289685810668951

/-! ## A182873.P18120437164987327351

`Δ[A233739(n+1)+A031215(n+1)]`
-/

namespace A182873.P18120437164987327351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233739 (n + 1) + A031215 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P18120437164987327351

/-! ## A182873.P516881862823425409

`Δ[A233739(n+1)+A000040(2*(n+1))]`
-/

namespace A182873.P516881862823425409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233739 (n + 1) + A000040 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P516881862823425409

/-! ## A182873.P17636420527206438290

`Δ[A000040(A179196(n+1))]`
-/

namespace A182873.P17636420527206438290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A179196 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P17636420527206438290

/-! ## A182873.P5668270828616177828

`Δ[record[A104272(A368695(n))]]`
-/

namespace A182873.P5668270828616177828
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (A368695 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P5668270828616177828

/-! ## A182873.P5293047153825880485

`A104272(n+2)-A034694(A084139(n))`
-/

namespace A182873.P5293047153825880485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 2) - A034694 (A084139 n).toNat

end

end A182873.P5293047153825880485

/-! ## A182873.P8038550183667651427

`Δ[A034694(A084139(n))]`
-/

namespace A182873.P8038550183667651427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A084139 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P8038550183667651427

/-! ## A182873.P6760229027075048137

`Δ[A047268(A084139(n)+1)]`
-/

namespace A182873.P6760229027075048137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047268 (A084139 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P6760229027075048137

/-! ## A182873.P5218522534567849756

`Δ[A047268(A084140(1+n))]`
-/

namespace A182873.P5218522534567849756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047268 (A084140 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P5218522534567849756

/-! ## A182873.P10491698232183719317

`Δ[A194659(n+1)+A194658(n+1)]`
-/

namespace A182873.P10491698232183719317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194659 (n + 1) + A194658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P10491698232183719317

/-! ## A182873.P18425616734580778074

`Δ[A162996(n+1)-A163160(n+1)]`
-/

namespace A182873.P18425616734580778074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162996 (n + 1) - A163160 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P18425616734580778074

/-! ## A182873.P892524566130774504

`Δ[A064989(A168425(n+1))]`
-/

namespace A182873.P892524566130774504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A168425 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182873.P892524566130774504

/-!
# A182874: Least Ramanujan prime having a gap of 2n to the next Ramanujan prime.

The programs for A182874, there is no canonical definition to state claims against.
-/

/-! ## A182874.P14917087967753336804

`A182875(n+1)-2*(n+1)`
-/

namespace A182874.P14917087967753336804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182875 (n + 1) - (2 * (n + 1) : ℤ)

end

end A182874.P14917087967753336804

/-! ## A182874.P13886356047344706384

`A182875(n+1)-A016789(n)+n`
-/

namespace A182874.P13886356047344706384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182875 (n + 1) - A016789 n + (n : ℤ)

end

end A182874.P13886356047344706384

/-! ## A182874.P4763881200581072831

`A182875(n+1)-(n+1)-A000027(n+1)`
-/

namespace A182874.P4763881200581072831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182875 (n + 1) - (n + 1 : ℤ) - A000027 (n + 1)

end

end A182874.P4763881200581072831

/-! ## A182874.P617921363176622902

`A000230(n+1)+A182875(n+1)-A001632(n+1)`
-/

namespace A182874.P617921363176622902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000230 (n + 1) + (A182875 (n + 1) - A001632 (n + 1))

end

end A182874.P617921363176622902

/-!
# A182875: Least Ramanujan prime having a gap of 2n to the previous Ramanujan prime.

The programs for A182875, there is no canonical definition to state claims against.
-/

/-! ## A182875.P11278138380523299958

`A182874(n+1)+2*(n+1)`
-/

namespace A182875.P11278138380523299958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182874 (n + 1) + (2 * (n + 1) : ℤ)

end

end A182875.P11278138380523299958

/-! ## A182875.P3212711908198322301

`A317108(n+1)+A182874(n+1)`
-/

namespace A182875.P3212711908198322301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317108 (n + 1) + A182874 (n + 1)

end

end A182875.P3212711908198322301

/-! ## A182875.P11958088551632958632

`A317440(n+1)+A182874(n+1)`
-/

namespace A182875.P11958088551632958632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) + A182874 (n + 1)

end

end A182875.P11958088551632958632

/-! ## A182875.P4578607642684462504

`A189628(n+1)+A284880(n+1)+A182874(n+1)`
-/

namespace A182875.P4578607642684462504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189628 (n + 1) + (A284880 (n + 1) + A182874 (n + 1))

end

end A182875.P4578607642684462504

/-!
# A182876: Ramanujan primes that begin a record gap to the next Ramanujan prime.

The programs for A182876, there is no canonical definition to state claims against.
-/

/-! ## A182876.P1276678953449092192

`A175584(A134611(2*n+1)-n)`
-/

namespace A182876.P1276678953449092192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175584 (A134611 (2 * n + 1) - (n : ℤ)).toNat

end

end A182876.P1276678953449092192

/-!
# A182877: Record gaps between Ramanujan primes.

The programs for A182877, there is no canonical definition to state claims against.
-/

/-! ## A182877.P8145516537841422878

`record[A182873(n+1)]`
-/

namespace A182877.P8145516537841422878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182877.P8145516537841422878

/-! ## A182877.P3519823146508500216

`record[A104272(n+2)-A104272(n+1)]`
-/

namespace A182877.P3519823146508500216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 2) - A104272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182877.P3519823146508500216

/-! ## A182877.P17746762471492588134

`record[A104272(n+2)-A034694(A084139(n))]`
-/

namespace A182877.P17746762471492588134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 2) - A034694 (A084139 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182877.P17746762471492588134

/-! ## A182877.P2224588358993070405

`record[A194184(n+2)+A001223(A179196(n+1))]`
-/

namespace A182877.P2224588358993070405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194184 (n + 2) + A001223 (A179196 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A182877.P2224588358993070405

/-!
# A182878: Triangle read by rows: T(n,k) is the number of lattice paths L_n of weight n having length k (0 <= k <= n). These are paths that start at (0,0) and end on the horizontal axis and whose steps are of the following four kinds: a (1,0)-step with weight 1, a (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1.

The programs for A182878, the canonical program `A182878.P4154879781830140628` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182878 has offset 0).

The definition of A182878 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182878.P4154879781830140628

`C(col(n), row(n)-col(n))²`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182878

/-- `C(col(n), row(n)-col(n))²` -/
def P4154879781830140628.Spec : Prop :=
  ∀ n, (P4154879781830140628.a n : ℤ) = A182878 n

theorem P4154879781830140628.correct : P4154879781830140628.Spec := by
  intro n
  simp only [A182878]

end A182878

/-! ## A182878.P6697819394207233124

`C(col(n), row(n)-col(n))^2`
-/

namespace A182878.P6697819394207233124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat ^ 2

end

end A182878.P6697819394207233124

namespace A182878

/-- `C(col(n), row(n)-col(n))^2` -/
def P6697819394207233124.Spec : Prop :=
  ∀ n, (P6697819394207233124.a n : ℤ) = A182878 n

/-- Found by the tactic `unfold`. -/
theorem P6697819394207233124.correct : P6697819394207233124.Spec := by
  sequence_tactic Tactics.unfold [A182878] [A182878.P6697819394207233124.a, A182878.P4154879781830140628.a] []

end A182878

/-! ## A182878.P15225310473698703682

`C(col(n), row(n)-col(n))*C(col(n), row(n)-col(n))`
-/

namespace A182878.P15225310473698703682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat * Nat.choose (SequenceMachineLib.triCol n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A182878.P15225310473698703682

namespace A182878

/-- `C(col(n), row(n)-col(n))*C(col(n), row(n)-col(n))` -/
def P15225310473698703682.Spec : Prop :=
  ∀ n, (P15225310473698703682.a n : ℤ) = A182878 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15225310473698703682.correct : P15225310473698703682.Spec := by
  sequence_tactic Tactics.unfold_ring [A182878] [A182878.P15225310473698703682.a, A182878.P4154879781830140628.a] []

end A182878

/-! ## A182878.P1258532151979532506

`C(n-C(∑[char[∑[n]]], 2), C(comp[∑[n]]-n, 2)-(n+1))²`
-/

namespace A182878.P1258532151979532506
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)).toNat ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)).toNat ^ 2

end

end A182878.P1258532151979532506

namespace A182878

/-- `C(n-C(∑[char[∑[n]]], 2), C(comp[∑[n]]-n, 2)-(n+1))²` -/
def P1258532151979532506.Spec : Prop :=
  ∀ n, (P1258532151979532506.a n : ℤ) = A182878 n

end A182878

/-! ## A182878.P14573389009893080947

`A026729(n)²`
-/

namespace A182878.P14573389009893080947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n ^ 2

end

end A182878.P14573389009893080947

namespace A182878

/-- `A026729(n)²` -/
def P14573389009893080947.Spec : Prop :=
  ∀ n, P14573389009893080947.a n = A182878 n

/-- Found by the tactic `unfold_references`. -/
theorem P14573389009893080947.correct : P14573389009893080947.Spec := by
  sequence_tactic Tactics.unfold_references [A182878] [A182878.P14573389009893080947.a, A182878.P4154879781830140628.a] [A026729, A026729.P5007211458474426246.a] {features := ["choose"]}

end A182878

/-! ## A182878.P11122554366189542639

`A109466(n)²`
-/

namespace A182878.P11122554366189542639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109466 n ^ 2

end

end A182878.P11122554366189542639

namespace A182878

/-- `A109466(n)²` -/
def P11122554366189542639.Spec : Prop :=
  ∀ n, P11122554366189542639.a n = A182878 n

end A182878

/-! ## A182878.P2234267890730801367

`A026729(n)*A059674(n)`
-/

namespace A182878.P2234267890730801367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n * A059674 n

end

end A182878.P2234267890730801367

namespace A182878

/-- `A026729(n)*A059674(n)` -/
def P2234267890730801367.Spec : Prop :=
  ∀ n, P2234267890730801367.a n = A182878 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2234267890730801367.correct : P2234267890730801367.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A182878] [A182878.P2234267890730801367.a, A182878.P4154879781830140628.a] [A026729, A026729.P5007211458474426246.a, A059674, A059674.P5486454070923178078.a]

end A182878

/-! ## A182878.P10773574055799306547

`A052553(A061579(n))²`
-/

namespace A182878.P10773574055799306547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 (A061579 n).toNat ^ 2

end

end A182878.P10773574055799306547

namespace A182878

/-- `A052553(A061579(n))²` -/
def P10773574055799306547.Spec : Prop :=
  ∀ n, P10773574055799306547.a n = A182878 n

end A182878

/-! ## A182878.P17917171441700792727

`A057094(comp[∑[n]])²`
-/

namespace A182878.P17917171441700792727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057094 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 2

end

end A182878.P17917171441700792727

namespace A182878

/-- `A057094(comp[∑[n]])²` -/
def P17917171441700792727.Spec : Prop :=
  ∀ n, P17917171441700792727.a n = A182878 n

end A182878

/-! ## A182878.P11817738232319187992

`A284938(comp[∑[n]]+1)²`
-/

namespace A182878.P11817738232319187992
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284938 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) ^ 2

end

end A182878.P11817738232319187992

namespace A182878

/-- `A284938(comp[∑[n]]+1)²` -/
def P11817738232319187992.Spec : Prop :=
  ∀ n, P11817738232319187992.a n = A182878 n

end A182878

/-! ## A182878.P7690574312413492139

`A105868(n)²/A008459(n)`
-/

namespace A182878.P7690574312413492139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105868 n ^ 2 : ℚ) / (A008459 n : ℚ)

end

end A182878.P7690574312413492139

namespace A182878

/-- `A105868(n)²/A008459(n)` -/
def P7690574312413492139.Spec : Prop :=
  ∀ n, P7690574312413492139.a n = (A182878 n : ℚ)

end A182878

/-!
# A182879: The sum of the lengths of all weighted lattice paths in L_n.

The programs for A182879, the canonical program `A182879.P850954047730876859` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182879 has offset 0).

The definition of A182879 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182879.P850954047730876859

`∑{#}[n, #*C(#, n-#)²]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182879

/-- `∑{#}[n, #*C(#, n-#)²]` -/
def P850954047730876859.Spec : Prop :=
  ∀ n, (P850954047730876859.a n : ℤ) = A182879 n

theorem P850954047730876859.correct : P850954047730876859.Spec := by
  intro n
  simp only [A182879]

end A182879

/-! ## A182879.P15844244756096393795

`A182884(1+n)-A051286(n)`
-/

namespace A182879.P15844244756096393795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (1 + n) - A051286 n

end

end A182879.P15844244756096393795

namespace A182879

/-- `A182884(1+n)-A051286(n)` -/
def P15844244756096393795.Spec : Prop :=
  ∀ n, P15844244756096393795.a n = A182879 n

end A182879

/-! ## A182879.P13034562504759186808

`A182887(n)+2*A182881(n)`
-/

namespace A182879.P13034562504759186808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182887 n + 2 * A182881 n

end

end A182879.P13034562504759186808

namespace A182879

/-- `A182887(n)+2*A182881(n)` -/
def P13034562504759186808.Spec : Prop :=
  ∀ n, P13034562504759186808.a n = A182879 n

end A182879

/-! ## A182879.P1460914653595792906

`A182884(n+1)-A077419(2*n)`
-/

namespace A182879.P1460914653595792906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (n + 1) - A077419 (2 * n)

end

end A182879.P1460914653595792906

namespace A182879

/-- `A182884(n+1)-A077419(2*n)` -/
def P1460914653595792906.Spec : Prop :=
  ∀ n, P1460914653595792906.a n = A182879 n

end A182879

/-! ## A182879.P14262591508376773833

`A182884(n+1)-Δ[A201631(n+1)-A091964(n)]`
-/

namespace A182879.P14262591508376773833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201631 (n + 1) - A091964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (n + 1) - (f1 (n + 1) - f1 n)

end

end A182879.P14262591508376773833

namespace A182879

/-- `A182884(n+1)-Δ[A201631(n+1)-A091964(n)]` -/
def P14262591508376773833.Spec : Prop :=
  ∀ n, P14262591508376773833.a n = A182879 n

end A182879

/-! ## A182879.P12355859369368174542

`A182884(n+1)-A079487(∑[4*n])`
-/

namespace A182879.P12355859369368174542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (n + 1) - A079487 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182879.P12355859369368174542

namespace A182879

/-- `A182884(n+1)-A079487(∑[4*n])` -/
def P12355859369368174542.Spec : Prop :=
  ∀ n, P12355859369368174542.a n = A182879 n

end A182879

/-!
# A182880: Triangle read by rows: T(n,k) is the number of weighted lattice paths in L_n having k (1,1)-steps. L_n is the set of lattice paths of weight n that start at (0,0) and end on the horizontal axis and whose steps are of the following four kinds: a (1,0)-step with weight 1; a (1,0)-step with weight 2; a (1,1)-step with weight 2; a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182880, there is no canonical definition to state claims against.
-/

/-! ## A182880.P12912972462693084078

`A182898(n)-A000122(A182898(3*n+4))`
-/

namespace A182880.P12912972462693084078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182898 n - A000122 (A182898 (3 * n + 4)).toNat

end

end A182880.P12912972462693084078

/-!
# A182881: Number of (1,1)-steps in all weighted lattice paths in L_n.

The programs for A182881, there is no canonical definition to state claims against.
-/

/-! ## A182881.P3993058077416831175

`(A182879(n)-A182887(n))/2`
-/

namespace A182881.P3993058077416831175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182879 n - A182887 n : ℚ) / 2

end

end A182881.P3993058077416831175

/-! ## A182881.P16589799312268489512

`(A182879(n)-A182887(n))*A000032(C(2, n))^(-1)`
-/

namespace A182881.P16589799312268489512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182879 n - A182887 n : ℚ) * (A000032 (Nat.choose 2 n) : ℚ) ^ (-1 : ℤ)

end

end A182881.P16589799312268489512

/-! ## A182881.P18446224265454658106

`A014682(A182879(n)-A182887(n))`
-/

namespace A182881.P18446224265454658106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A182879 n - A182887 n).toNat

end

end A182881.P18446224265454658106

/-! ## A182881.P564026830767799090

`A273943(A182879(n)-A182887(n))`
-/

namespace A182881.P564026830767799090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A182879 n - A182887 n).toNat

end

end A182881.P564026830767799090

/-! ## A182881.P12017200140113851071

`A004525(A182879(n)-A182887(n))`
-/

namespace A182881.P12017200140113851071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A182879 n - A182887 n).toNat

end

end A182881.P12017200140113851071

/-!
# A182882: Triangle read by rows: T(n,k) is the number of weighted lattice paths in L_n having k (1,0)-steps of weight 1. L_n is the set of lattice paths of weight n that start at (0,0) , end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1; an (1,0)-step with weight 2; a (1,1)-step with weight 2; a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182882, there is no canonical definition to state claims against.
-/

/-! ## A182882.P7679680358191984417

`A056175(6^A104579(n))`
-/

namespace A182882.P7679680358191984417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A104579 n : ℤ))).toNat

end

end A182882.P7679680358191984417

/-! ## A182882.P16116127085185641593

`A097429(∑{d}[A104579(n)², #]+3)`
-/

namespace A182882.P16116127085185641593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104579 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097429 (∑ d ∈ Nat.divisors (f1 n).natAbs, d + 3)

end

end A182882.P16116127085185641593

/-! ## A182882.P1328210099674486385

`A192190(A337470(n+1))`
-/

namespace A182882.P1328210099674486385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192190 (A337470 (n + 1)).toNat

end

end A182882.P1328210099674486385

/-! ## A182882.P610630245353061291

`A265609(gcd(A294730(3*n+5), A322464(n+1)))`
-/

namespace A182882.P610630245353061291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265609 (Int.gcd (A294730 (3 * n + 5)) (A322464 (n + 1)))

end

end A182882.P610630245353061291

/-!
# A182883: Number of weighted lattice paths of weight n having no (1,0)-steps of weight 1.

The programs for A182883, the canonical program `A182883.P8453407138531904743` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182883 has offset 0).

The definition of A182883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 352 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182883.P8453407138531904743

`∑{#}[floor(n/2), C(n-#, #)*C(#, n-2*#)]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A182883

/-- `∑{#}[floor(n/2), C(n-#, #)*C(#, n-2*#)]` -/
def P8453407138531904743.Spec : Prop :=
  ∀ n, (P8453407138531904743.a n : ℤ) = A182883 n

theorem P8453407138531904743.correct : P8453407138531904743.Spec := by
  intro n
  simp only [A182883]

end A182883

/-! ## A182883.P2159363230055159005

`A098123(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A182883.P2159363230055159005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A098123 n + a (n - 2)

end

end A182883.P2159363230055159005

namespace A182883

/-- `A098123(n)+a(n-2)` -/
def P2159363230055159005.Spec : Prop :=
  ∀ n, P2159363230055159005.a n = A182883 n

end A182883

/-! ## A182883.P7130338780751354253

`∑[A098123(n)]-a(n-A057427(n))` with `a(0)=1`
-/

namespace A182883.P7130338780751354253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098123 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a ((n : ℤ) - A057427 n).toNat

end

end A182883.P7130338780751354253

namespace A182883

/-- `∑[A098123(n)]-a(n-A057427(n))` -/
def P7130338780751354253.Spec : Prop :=
  ∀ n, P7130338780751354253.a n = A182883 n

end A182883

/-! ## A182883.P13964292137914121106

`∑[A098123(n)]-a(n-(1-A000007(n)))` with `a(0)=1, a(1)=0`
-/

namespace A182883.P13964292137914121106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098123 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a ((n : ℤ) - (1 - A000007 n)).toNat

end

end A182883.P13964292137914121106

namespace A182883

/-- `∑[A098123(n)]-a(n-(1-A000007(n)))` -/
def P13964292137914121106.Spec : Prop :=
  ∀ n, P13964292137914121106.a n = A182883 n

end A182883

/-! ## A182883.P6143037967506929805

`∑[A098123(n)%A136417(n)²]-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A182883.P6143037967506929805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098123 n) (A136417 n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A182883.P6143037967506929805

namespace A182883

/-- `∑[A098123(n)%A136417(n)²]-a(n-1)` -/
def P6143037967506929805.Spec : Prop :=
  ∀ n, P6143037967506929805.a n = A182883 n

end A182883

/-! ## A182883.P18417231001525466400

`∑{#}[n, (-1)^(n-#)*C(n, #)*A217661(#)]`
-/

namespace A182883.P18417231001525466400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A217661 k : ℚ)

end

end A182883.P18417231001525466400

namespace A182883

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A217661(#)]` -/
def P18417231001525466400.Spec : Prop :=
  ∀ n, P18417231001525466400.a n = (A182883 n : ℚ)

end A182883

/-! ## A182883.P6913664542628544676

`A182882(∑[n])`
-/

namespace A182883.P6913664542628544676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182882 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182883.P6913664542628544676

namespace A182883

/-- `A182882(∑[n])` -/
def P6913664542628544676.Spec : Prop :=
  ∀ n, P6913664542628544676.a n = A182883 n

end A182883

/-! ## A182883.P16244759706883050440

`A242498(A242477(n))+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A182883.P16244759706883050440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A242498 (A242477 n).toNat + a (n - 2)

end

end A182883.P16244759706883050440

namespace A182883

/-- `A242498(A242477(n))+a(n-2)` -/
def P16244759706883050440.Spec : Prop :=
  ∀ n, P16244759706883050440.a n = A182883 n

end A182883

/-!
# A182884: Number of (1,0)-steps of weight 1 in all weighted lattice paths in L_n.

The programs for A182884, there is no canonical definition to state claims against.
-/

/-! ## A182884.P12195124938159111172

`A182887(n)-a(n-1)` with `a(0)=0`
-/

namespace A182884.P12195124938159111172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A182887 n - a (n - 1)

end

end A182884.P12195124938159111172

/-! ## A182884.P12775940546941874043

`∑[A033999(n)*A182887(n)]*A033999(n)`
-/

namespace A182884.P12775940546941874043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A182887 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A182884.P12775940546941874043

/-! ## A182884.P14269603941741213013

`A182879(n)-2*A182881(n)-a(n-1)` with `a(0)=0`
-/

namespace A182884.P14269603941741213013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A182879 n - 2 * A182881 n - a (n - 1)

end

end A182884.P14269603941741213013

/-! ## A182884.P17623988397334174358

`A299499(A000124(n))%(7^n)`
-/

namespace A182884.P17623988397334174358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A299499 (A000124 n).toNat) (7 ^ n : ℤ)

end

end A182884.P17623988397334174358

/-! ## A182884.P10798813607900807764

`A299499(A000124(n))-A000007(n)`
-/

namespace A182884.P10798813607900807764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299499 (A000124 n).toNat - A000007 n

end

end A182884.P10798813607900807764

/-!
# A182886: Triangle read by rows: T(n,k) is the number of weighted lattice paths in L_n having k (1,0)-steps. These are paths that start at (0,0), end on the horizontal axis and whose steps are of the following four kinds: a (1,0)-step with weight 1; a (1,0)-step with weight 2; a (1,1)-step with weight 2; a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182886, there is no canonical definition to state claims against.
-/

/-! ## A182886.P6310814786070659595

`gcd(2*A088722(A178381(n)), A026729(n))`
-/

namespace A182886.P6310814786070659595
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A088722 (A178381 n).toNat) (A026729 n)

end

end A182886.P6310814786070659595

/-! ## A182886.P16576105078468049113

`gcd(A026729(n), A035614(A153643(n)))`
-/

namespace A182886.P16576105078468049113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026729 n) (A035614 (A153643 n).toNat)

end

end A182886.P16576105078468049113

/-! ## A182886.P5939578157222324907

`lcm(A179930(A202849(n)), A246180(n))`
-/

namespace A182886.P5939578157222324907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A179930 (A202849 n).toNat) (A246180 n)

end

end A182886.P5939578157222324907

/-! ## A182886.P11423937525986327820

`A081153(A106240(n+1))+A026729(n)`
-/

namespace A182886.P11423937525986327820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081153 (A106240 (n + 1)).toNat + A026729 n

end

end A182886.P11423937525986327820

/-! ## A182886.P7069898411186724070

`A081153(A106240(n+1))+A076833(n+1)`
-/

namespace A182886.P7069898411186724070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081153 (A106240 (n + 1)).toNat + A076833 (n + 1)

end

end A182886.P7069898411186724070

/-!
# A182887: Number of (1,0)-steps in all weighted lattice paths in L_n.

The programs for A182887, there is no canonical definition to state claims against.
-/

/-! ## A182887.P9627147470289928083

`A182884(A004273(n)-n)+A182884(n)`
-/

namespace A182887.P9627147470289928083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (A004273 n - (n : ℤ)).toNat + A182884 n

end

end A182887.P9627147470289928083

/-! ## A182887.P6668088042189702728

`A182879(n)-2*A182881(n)`
-/

namespace A182887.P6668088042189702728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182879 n - 2 * A182881 n

end

end A182887.P6668088042189702728

/-! ## A182887.P1383035606701270491

`A182879(n)-A005843(A182881(n))`
-/

namespace A182887.P1383035606701270491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182879 n - A005843 (A182881 n).toNat

end

end A182887.P1383035606701270491

/-! ## A182887.P11966162840190110032

`A182884(n+1)-A051286(n)-A005843(A182881(n))`
-/

namespace A182887.P11966162840190110032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (n + 1) - A051286 n - A005843 (A182881 n).toNat

end

end A182887.P11966162840190110032

/-! ## A182887.P1999711447715279958

`A182884(n+1)-A077419(2*n)-A005843(A182881(n))`
-/

namespace A182887.P1999711447715279958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182884 (n + 1) - A077419 (2 * n) - A005843 (A182881 n).toNat

end

end A182887.P1999711447715279958

/-!
# A182888: Triangle read by rows: T(n,k) is the number of weighted lattice paths in L_n having k (1,0)-steps at level 0. These are paths of weight n that start at (0,0) , end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182888, there is no canonical definition to state claims against.
-/

/-! ## A182888.P18420735489063993011

`A276974(A267401(n+1))+A051162(A065600(n))`
-/

namespace A182888.P18420735489063993011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276974 (A267401 (n + 1)).toNat + A051162 (A065600 n).toNat

end

end A182888.P18420735489063993011

/-! ## A182888.P1933043214266629856

`A105972(A055140(n))`
-/

namespace A182888.P1933043214266629856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105972 (A055140 n).toNat

end

end A182888.P1933043214266629856

/-! ## A182888.P6976890512615643058

`A089293(A327125(n))`
-/

namespace A182888.P6976890512615643058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089293 (A327125 n).toNat

end

end A182888.P6976890512615643058

/-! ## A182888.P1010647696781695184

`A086460(A187829(n+1))`
-/

namespace A182888.P1010647696781695184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086460 (A187829 (n + 1)).toNat

end

end A182888.P1010647696781695184

/-! ## A182888.P7520837166773320128

`A178489(A322731(n+1))`
-/

namespace A182888.P7520837166773320128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178489 (A322731 (n + 1)).toNat

end

end A182888.P7520837166773320128

/-!
# A182889: Number of weighted lattice paths in L_n having no (1,0)-steps at level 0. The members of L_n are paths of weight n that start at (0,0), end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182889, there is no canonical definition to state claims against.
-/

/-! ## A182889.P8034547084296783804

`A182888(∑[n])`
-/

namespace A182889.P8034547084296783804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182888 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182889.P8034547084296783804

/-!
# A182890: Number of (1,0)-steps of weight 1 at level 0 in all weighted lattice paths in L_n.

The programs for A182890, the canonical program `A182890.P1146056889706245791` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182890 has offset 0).

The definition of A182890 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182890.P13500843394246830438

`ogf(x/(1-2x-x^2-2x^3+x^4))`
-/

namespace A182890.P13500843394246830438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -2, -1, -2, 1] n

end

end A182890.P13500843394246830438

namespace A182890

/-- `ogf(x/(1-2x-x^2-2x^3+x^4))` -/
def P13500843394246830438.Spec : Prop :=
  ∀ n, P13500843394246830438.a n = A182890 n

end A182890

/-! ## A182890.P1146056889706245791

`(A000045(2*n+2)-(-1)^n*A010892(n))/4`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A182890

/-- `(A000045(2*n+2)-(-1)^n*A010892(n))/4` -/
def P1146056889706245791.Spec : Prop :=
  ∀ n, P1146056889706245791.a n = (A182890 n : ℚ)

end A182890

/-! ## A182890.P3555181254185275094

`∑{#}[n, C(2*n-2*#, 2*#+1)/2]`
-/

namespace A182890.P3555181254185275094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose ((2 * n : ℤ) - (2 * k : ℤ)).toNat (2 * k + 1) : ℚ) / 2

end

end A182890.P3555181254185275094

namespace A182890

/-- `∑{#}[n, C(2*n-2*#, 2*#+1)/2]` -/
def P3555181254185275094.Spec : Prop :=
  ∀ n, P3555181254185275094.a n = (A182890 n : ℚ)

end A182890

/-! ## A182890.P7783563121683757132

`Δ[A004697(Δ[n²])]`
-/

namespace A182890.P7783563121683757132
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004697 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182890.P7783563121683757132

namespace A182890

/-- `Δ[A004697(Δ[n²])]` -/
def P7783563121683757132.Spec : Prop :=
  ∀ n, P7783563121683757132.a n = A182890 n

end A182890

/-! ## A182890.P5503961711860707622

`Δ[A293552(Δ[n²])]`
-/

namespace A182890.P5503961711860707622
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182890.P5503961711860707622

namespace A182890

/-- `Δ[A293552(Δ[n²])]` -/
def P5503961711860707622.Spec : Prop :=
  ∀ n, P5503961711860707622.a n = A182890 n

end A182890

/-! ## A182890.P17094993033551490480

`Δ[A293553(Δ[n²])]`
-/

namespace A182890.P17094993033551490480
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293553 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182890.P17094993033551490480

namespace A182890

/-- `Δ[A293553(Δ[n²])]` -/
def P17094993033551490480.Spec : Prop :=
  ∀ n, P17094993033551490480.a n = A182890 n

end A182890

/-! ## A182890.P16122035802851803367

`A293553(2*(n+1))`
-/

namespace A182890.P16122035802851803367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293553 (2 * (n + 1))

end

end A182890.P16122035802851803367

namespace A182890

/-- `A293553(2*(n+1))` -/
def P16122035802851803367.Spec : Prop :=
  ∀ n, P16122035802851803367.a n = A182890 n

end A182890

/-! ## A182890.P1810654727709311091

`A179042(2*n)-n`
-/

namespace A182890.P1810654727709311091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179042 (2 * n) - (n : ℤ)

end

end A182890.P1810654727709311091

namespace A182890

/-- `A179042(2*n)-n` -/
def P1810654727709311091.Spec : Prop :=
  ∀ n, P1810654727709311091.a n = A182890 n

end A182890

/-! ## A182890.P7187813770153186005

`A182895(n)-a(n-1)` with `a(0)=0`
-/

namespace A182890.P7187813770153186005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A182895 n - a (n - 1)

end

end A182890.P7187813770153186005

namespace A182890

/-- `A182895(n)-a(n-1)` -/
def P7187813770153186005.Spec : Prop :=
  ∀ n, P7187813770153186005.a n = A182890 n

end A182890

/-! ## A182890.P12381345412311627696

`round((ϕ/2)²*A000045(2*n))`
-/

namespace A182890.P12381345412311627696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.goldenRatio / 2) ^ 2 * (A000045 (2 * n) : ℝ))

end

end A182890.P12381345412311627696

namespace A182890

/-- `round((ϕ/2)²*A000045(2*n))` -/
def P12381345412311627696.Spec : Prop :=
  ∀ n, P12381345412311627696.a n = A182890 n

end A182890

/-! ## A182890.P3522130823171610531

`A000045(2*n-1)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A182890.P3522130823171610531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  A000045 (2 * n - 1) + a (n - 3)

end

end A182890.P3522130823171610531

namespace A182890

/-- `A000045(2*n-1)+a(n-3)` -/
def P3522130823171610531.Spec : Prop :=
  ∀ n, P3522130823171610531.a n = A182890 n

end A182890

/-! ## A182890.P12045765726741730765

`A293552(2*n)+A004697(2*n+1)`
-/

namespace A182890.P12045765726741730765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 (2 * n) + A004697 (2 * n + 1)

end

end A182890.P12045765726741730765

namespace A182890

/-- `A293552(2*n)+A004697(2*n+1)` -/
def P12045765726741730765.Spec : Prop :=
  ∀ n, P12045765726741730765.a n = A182890 n

end A182890

/-! ## A182890.P15879844884980758372

`A293552(2*n+1)+A293552(2*n)-1`
-/

namespace A182890.P15879844884980758372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 (2 * n + 1) + (A293552 (2 * n) - 1)

end

end A182890.P15879844884980758372

namespace A182890

/-- `A293552(2*n+1)+A293552(2*n)-1` -/
def P15879844884980758372.Spec : Prop :=
  ∀ n, P15879844884980758372.a n = A182890 n

end A182890

/-! ## A182890.P2481189804298974163

`A004697(2*n+3)-A004697(2*n+1)`
-/

namespace A182890.P2481189804298974163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004697 (2 * n + 3) - A004697 (2 * n + 1)

end

end A182890.P2481189804298974163

namespace A182890

/-- `A004697(2*n+3)-A004697(2*n+1)` -/
def P2481189804298974163.Spec : Prop :=
  ∀ n, P2481189804298974163.a n = A182890 n

end A182890

/-! ## A182890.P17600165688609841233

`∑[A051449(2*(n+2))-A051449(2*n+3)]`
-/

namespace A182890.P17600165688609841233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051449 (2 * (n + 2)) - A051449 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182890.P17600165688609841233

namespace A182890

/-- `∑[A051449(2*(n+2))-A051449(2*n+3)]` -/
def P17600165688609841233.Spec : Prop :=
  ∀ n, P17600165688609841233.a n = A182890 n

end A182890

/-! ## A182890.P280484117349646371

`A004697(2*n+1)+A097325(2*n)+A004697(2*n)`
-/

namespace A182890.P280484117349646371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004697 (2 * n + 1) + (A097325 (2 * n) + A004697 (2 * n))

end

end A182890.P280484117349646371

namespace A182890

/-- `A004697(2*n+1)+A097325(2*n)+A004697(2*n)` -/
def P280484117349646371.Spec : Prop :=
  ∀ n, P280484117349646371.a n = A182890 n

end A182890

/-! ## A182890.P15144459206797209817

`Δ[A087953(n)/2]`
-/

namespace A182890.P15144459206797209817
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087953 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182890.P15144459206797209817

namespace A182890

/-- `Δ[A087953(n)/2]` -/
def P15144459206797209817.Spec : Prop :=
  ∀ n, P15144459206797209817.a n = (A182890 n : ℚ)

end A182890

/-! ## A182890.P8243588275794981745

`A094686(Δ[n²])/2`
-/

namespace A182890.P8243588275794981745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094686 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A182890.P8243588275794981745

namespace A182890

/-- `A094686(Δ[n²])/2` -/
def P8243588275794981745.Spec : Prop :=
  ∀ n, P8243588275794981745.a n = (A182890 n : ℚ)

end A182890

/-! ## A182890.P150568697932450279

`round(A001906(n+1)/4)`
-/

namespace A182890.P150568697932450279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001906 (n + 1) : ℚ) / 4)

end

end A182890.P150568697932450279

namespace A182890

/-- `round(A001906(n+1)/4)` -/
def P150568697932450279.Spec : Prop :=
  ∀ n, P150568697932450279.a n = A182890 n

end A182890

/-! ## A182890.P13176357442610280777

`A293505(2*(n+1))/2`
-/

namespace A182890.P13176357442610280777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293505 (2 * (n + 1)) : ℚ) / 2

end

end A182890.P13176357442610280777

namespace A182890

/-- `A293505(2*(n+1))/2` -/
def P13176357442610280777.Spec : Prop :=
  ∀ n, P13176357442610280777.a n = (A182890 n : ℚ)

end A182890

/-!
# A182892: Number of weighted lattice paths in L_n having no (1,0)-steps of weight 2 at level 0.

The programs for A182892, there is no canonical definition to state claims against.
-/

/-! ## A182892.P2293989566930377933

`A182891(∑[ceil(n/2)])`
-/

namespace A182892.P2293989566930377933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182891 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A182892.P2293989566930377933

/-! ## A182892.P11531149566697134509

`A403682(A112483(n+1))`
-/

namespace A182892.P11531149566697134509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403682 (A112483 (n + 1)).toNat

end

end A182892.P11531149566697134509

/-!
# A182893: Triangle read by rows: T(n,k) is the number of weighted lattice paths in L_n having k (1,0)-steps at level 0. The members of L_n are paths of weight n that start at (0,0) , end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182893, there is no canonical definition to state claims against.
-/

/-! ## A182893.P12216412453526193242

`A030998(A126465(n)*A247299(n))`
-/

namespace A182893.P12216412453526193242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030998 (A126465 n * A247299 n).toNat

end

end A182893.P12216412453526193242

/-! ## A182893.P11244454669945227684

`gcd(A026729(n), A125079(A022133(n)))`
-/

namespace A182893.P11244454669945227684
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026729 n) (A125079 (A022133 n).toNat)

end

end A182893.P11244454669945227684

/-! ## A182893.P3956030876958669491

`A160382(A292322(n+1))`
-/

namespace A182893.P3956030876958669491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160382 (A292322 (n + 1)).toNat

end

end A182893.P3956030876958669491

/-! ## A182893.P6650014432806153564

`A336939(A343599(n+1))`
-/

namespace A182893.P6650014432806153564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336939 (A343599 (n + 1)).toNat

end

end A182893.P6650014432806153564

/-!
# A182894: Number of weighted lattice paths in L_n having no (1,0)-steps at level 0. The members of L_n are paths of weight n that start at (0,0) , end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182894, there is no canonical definition to state claims against.
-/

/-! ## A182894.P15889025227951473144

`A182893(∑[n])`
-/

namespace A182894.P15889025227951473144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182893 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A182894.P15889025227951473144

/-!
# A182895: Number of (1,0)-steps at level 0 in all weighted lattice paths in L_n.

The programs for A182895, the canonical program `A182895.P10123971015645176101` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182895 has offset 0).

The definition of A182895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A182895.P10123971015645176101

`(A000032(2*n+1)-A010892(2*n))/4`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A182895

/-- `(A000032(2*n+1)-A010892(2*n))/4` -/
def P10123971015645176101.Spec : Prop :=
  ∀ n, P10123971015645176101.a n = (A182895 n : ℚ)

end A182895

/-! ## A182895.P11211741426402877388

`ogf((x+x^2)/(1-2x-x^2-2x^3+x^4))`
-/

namespace A182895.P11211741426402877388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1] [1, -2, -1, -2, 1] n

end

end A182895.P11211741426402877388

namespace A182895

/-- `ogf((x+x^2)/(1-2x-x^2-2x^3+x^4))` -/
def P11211741426402877388.Spec : Prop :=
  ∀ n, P11211741426402877388.a n = A182895 n

end A182895

/-! ## A182895.P18100996742724523301

`A227047(Δ[n²])`
-/

namespace A182895.P18100996742724523301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227047 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A182895.P18100996742724523301

namespace A182895

/-- `A227047(Δ[n²])` -/
def P18100996742724523301.Spec : Prop :=
  ∀ n, P18100996742724523301.a n = A182895 n

end A182895

/-! ## A182895.P10632136380999034193

`∑[A227047(2*n)]`
-/

namespace A182895.P10632136380999034193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227047 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182895.P10632136380999034193

namespace A182895

/-- `∑[A227047(2*n)]` -/
def P10632136380999034193.Spec : Prop :=
  ∀ n, P10632136380999034193.a n = A182895 n

end A182895

/-! ## A182895.P3480572862714190553

`A293552(2*n)+A004697(2*(n+1))`
-/

namespace A182895.P3480572862714190553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 (2 * n) + A004697 (2 * (n + 1))

end

end A182895.P3480572862714190553

namespace A182895

/-- `A293552(2*n)+A004697(2*(n+1))` -/
def P3480572862714190553.Spec : Prop :=
  ∀ n, P3480572862714190553.a n = A182895 n

end A182895

/-! ## A182895.P9555078007782772154

`A293553(2*n+1)+A173173(2*n)`
-/

namespace A182895.P9555078007782772154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293553 (2 * n + 1) + A173173 (2 * n)

end

end A182895.P9555078007782772154

namespace A182895

/-- `A293553(2*n+1)+A173173(2*n)` -/
def P9555078007782772154.Spec : Prop :=
  ∀ n, P9555078007782772154.a n = A182895 n

end A182895

/-! ## A182895.P7143506119777265369

`A293553(2*(n+1))+A293553(2*n)`
-/

namespace A182895.P7143506119777265369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293553 (2 * (n + 1)) + A293553 (2 * n)

end

end A182895.P7143506119777265369

namespace A182895

/-- `A293553(2*(n+1))+A293553(2*n)` -/
def P7143506119777265369.Spec : Prop :=
  ∀ n, P7143506119777265369.a n = A182895 n

end A182895

/-! ## A182895.P12713724367826797243

`A293552(2*n+1)+A173173(2*n)-1`
-/

namespace A182895.P12713724367826797243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 (2 * n + 1) + (A173173 (2 * n) - 1)

end

end A182895.P12713724367826797243

namespace A182895

/-- `A293552(2*n+1)+A173173(2*n)-1` -/
def P12713724367826797243.Spec : Prop :=
  ∀ n, P12713724367826797243.a n = A182895 n

end A182895

/-! ## A182895.P10623790762688532906

`∑[A301773(n)/4]`
-/

namespace A182895.P10623790762688532906
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301773 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A182895.P10623790762688532906

namespace A182895

/-- `∑[A301773(n)/4]` -/
def P10623790762688532906.Spec : Prop :=
  ∀ n, P10623790762688532906.a n = (A182895 n : ℚ)

end A182895

/-! ## A182895.P8188947811017803342

`floor(∑[A000032(2*n)/4])`
-/

namespace A182895.P8188947811017803342
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 * n) : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A182895.P8188947811017803342

namespace A182895

/-- `floor(∑[A000032(2*n)/4])` -/
def P8188947811017803342.Spec : Prop :=
  ∀ n, P8188947811017803342.a n = A182895 n

end A182895

/-! ## A182895.P17041299399480195267

`Δ[floor((A000032(n+1)/(2*ϕ))²)]`
-/

namespace A182895.P17041299399480195267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A000032 (n + 1) : ℝ) / (2 * Real.goldenRatio)) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A182895.P17041299399480195267

namespace A182895

/-- `Δ[floor((A000032(n+1)/(2*ϕ))²)]` -/
def P17041299399480195267.Spec : Prop :=
  ∀ n, P17041299399480195267.a n = A182895 n

end A182895

/-! ## A182895.P2552146381348636008

`A182890(n+1)-A108479(n)`
-/

namespace A182895.P2552146381348636008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182890 (n + 1) - A108479 n

end

end A182895.P2552146381348636008

namespace A182895

/-- `A182890(n+1)-A108479(n)` -/
def P2552146381348636008.Spec : Prop :=
  ∀ n, P2552146381348636008.a n = A182895 n

end A182895

/-! ## A182895.P2179006045683392739

`A182890(n+1)-A005252(2*n)`
-/

namespace A182895.P2179006045683392739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182890 (n + 1) - A005252 (2 * n)

end

end A182895.P2179006045683392739

namespace A182895

/-- `A182890(n+1)-A005252(2*n)` -/
def P2179006045683392739.Spec : Prop :=
  ∀ n, P2179006045683392739.a n = A182895 n

end A182895

/-! ## A182895.P1092980593359678389

`A052952(2*n)-A131132(2*n)`
-/

namespace A182895.P1092980593359678389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052952 (2 * n) - A131132 (2 * n)

end

end A182895.P1092980593359678389

namespace A182895

/-- `A052952(2*n)-A131132(2*n)` -/
def P1092980593359678389.Spec : Prop :=
  ∀ n, P1092980593359678389.a n = A182895 n

end A182895

/-! ## A182895.P18396387032646957246

`A087953(n+1)-A293632(2*n+1)`
-/

namespace A182895.P18396387032646957246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087953 (n + 1) - A293632 (2 * n + 1)

end

end A182895.P18396387032646957246

namespace A182895

/-- `A087953(n+1)-A293632(2*n+1)` -/
def P18396387032646957246.Spec : Prop :=
  ∀ n, P18396387032646957246.a n = A182895 n

end A182895

/-! ## A182895.P1785700172827730682

`A087953(n+1)-A293633(2*n+1)`
-/

namespace A182895.P1785700172827730682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087953 (n + 1) - A293633 (2 * n + 1)

end

end A182895.P1785700172827730682

namespace A182895

/-- `A087953(n+1)-A293633(2*n+1)` -/
def P1785700172827730682.Spec : Prop :=
  ∀ n, P1785700172827730682.a n = A182895 n

end A182895

/-! ## A182895.P15907256741903376839

`A079962(2*n+1)-A005252(2*n)`
-/

namespace A182895.P15907256741903376839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079962 (2 * n + 1) - A005252 (2 * n)

end

end A182895.P15907256741903376839

namespace A182895

/-- `A079962(2*n+1)-A005252(2*n)` -/
def P15907256741903376839.Spec : Prop :=
  ∀ n, P15907256741903376839.a n = A182895 n

end A182895

/-! ## A182895.P17978869221562188614

`A079962(2*n+1)-A094686(2*n)`
-/

namespace A182895.P17978869221562188614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079962 (2 * n + 1) - A094686 (2 * n)

end

end A182895.P17978869221562188614

namespace A182895

/-- `A079962(2*n+1)-A094686(2*n)` -/
def P17978869221562188614.Spec : Prop :=
  ∀ n, P17978869221562188614.a n = A182895 n

end A182895

/-!
# A182897: Number of (1,-1)-returns to the horizontal axis in all weighted lattice paths in L_n. The members of L_n are paths of weight n that start at (0,0) , end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182897, the canonical program `A182897.P921418222973033245` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182897 has offset 0).

The definition of A182897 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A182897.P10617455045527789327

`A182899(n)/2`
-/

namespace A182897.P10617455045527789327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182899 n : ℚ) / 2

end

end A182897.P10617455045527789327

namespace A182897

/-- `A182899(n)/2` -/
def P10617455045527789327.Spec : Prop :=
  ∀ n, P10617455045527789327.a n = (A182897 n : ℚ)

end A182897

/-! ## A182897.P921418222973033245

`(A108479(n)-A051286(n))/2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A182897

/-- `(A108479(n)-A051286(n))/2` -/
def P921418222973033245.Spec : Prop :=
  ∀ n, P921418222973033245.a n = (A182897 n : ℚ)

end A182897

/-! ## A182897.P8342930760472550625

`(A005252(2*n)-A051286(n))/2`
-/

namespace A182897.P8342930760472550625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005252 (2 * n) - A051286 n : ℚ) / 2

end

end A182897.P8342930760472550625

namespace A182897

/-- `(A005252(2*n)-A051286(n))/2` -/
def P8342930760472550625.Spec : Prop :=
  ∀ n, P8342930760472550625.a n = (A182897 n : ℚ)

end A182897

/-! ## A182897.P17098862778341143750

`(A094686(2*n)-A051286(n))/2`
-/

namespace A182897.P17098862778341143750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094686 (2 * n) - A051286 n : ℚ) / 2

end

end A182897.P17098862778341143750

namespace A182897

/-- `(A094686(2*n)-A051286(n))/2` -/
def P17098862778341143750.Spec : Prop :=
  ∀ n, P17098862778341143750.a n = (A182897 n : ℚ)

end A182897

/-! ## A182897.P17449474475172369440

`(A108479(n)-A077419(2*n))/2`
-/

namespace A182897.P17449474475172369440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108479 n - A077419 (2 * n) : ℚ) / 2

end

end A182897.P17449474475172369440

namespace A182897

/-- `(A108479(n)-A077419(2*n))/2` -/
def P17449474475172369440.Spec : Prop :=
  ∀ n, P17449474475172369440.a n = (A182897 n : ℚ)

end A182897

/-!
# A182898: Triangle read by rows: T(n,k) is the number of weighted lattice paths in L_n having k returns to the horizontal axis (both from above and below). The members of L_n are paths of weight n that start at (0,0) , end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1. The weight of a path is the sum of the weights of its steps.

The programs for A182898, there is no canonical definition to state claims against.
-/

/-! ## A182898.P12475594705590360440

`or(A051765(A349862(n)), A182880(n))`
-/

namespace A182898.P12475594705590360440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A051765 (A349862 n).toNat) (A182880 n)

end

end A182898.P12475594705590360440

/-! ## A182898.P2805735464276858750

`A226914(A060215(n)+3)+A182880(n)`
-/

namespace A182898.P2805735464276858750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226914 (A060215 n + 3).toNat + A182880 n

end

end A182898.P2805735464276858750

/-! ## A182898.P11732910786137356248

`A226914(A309666(n+1)+3)+A182880(n)`
-/

namespace A182898.P11732910786137356248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226914 (A309666 (n + 1) + 3).toNat + A182880 n

end

end A182898.P11732910786137356248

/-! ## A182898.P2546410917002109915

`or(A035147(A244361(3*n+1)), A182880(n))`
-/

namespace A182898.P2546410917002109915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035147 (A244361 (3 * n + 1)).toNat) (A182880 n)

end

end A182898.P2546410917002109915

/-!
# A182899: Number of returns to the horizontal axis (both from above and below) in all weighted lattice paths in L_n.

The programs for A182899, the canonical program `A182899.P8776411436169530501` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A182899 has offset 0).

The definition of A182899 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A182897, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A182899.P8776411436169530501

`2*A182897(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A182899

/-- `2*A182897(n)` -/
def P8776411436169530501.Spec : Prop :=
  ∀ n, P8776411436169530501.a n = A182899 n

theorem P8776411436169530501.correct : P8776411436169530501.Spec := by
  intro n
  simp only [A182899]

end A182899

/-! ## A182899.P8633598639876170516

`A108479(n)-A051286(n)`
-/

namespace A182899.P8633598639876170516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108479 n - A051286 n

end

end A182899.P8633598639876170516

namespace A182899

/-- `A108479(n)-A051286(n)` -/
def P8633598639876170516.Spec : Prop :=
  ∀ n, P8633598639876170516.a n = A182899 n

end A182899

/-! ## A182899.P7805859951895254206

`A005252(2*n)-A051286(n)`
-/

namespace A182899.P7805859951895254206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005252 (2 * n) - A051286 n

end

end A182899.P7805859951895254206

namespace A182899

/-- `A005252(2*n)-A051286(n)` -/
def P7805859951895254206.Spec : Prop :=
  ∀ n, P7805859951895254206.a n = A182899 n

end A182899

/-! ## A182899.P16314141089931338667

`A094686(2*n)-A051286(n)`
-/

namespace A182899.P16314141089931338667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (2 * n) - A051286 n

end

end A182899.P16314141089931338667

namespace A182899

/-- `A094686(2*n)-A051286(n)` -/
def P16314141089931338667.Spec : Prop :=
  ∀ n, P16314141089931338667.a n = A182899 n

end A182899

/-! ## A182899.P3255343248453240486

`A108479(n)-A077419(2*n)`
-/

namespace A182899.P3255343248453240486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108479 n - A077419 (2 * n)

end

end A182899.P3255343248453240486

namespace A182899

/-- `A108479(n)-A077419(2*n)` -/
def P3255343248453240486.Spec : Prop :=
  ∀ n, P3255343248453240486.a n = A182899 n

end A182899

/-! ## A182899.P1239223413214048211

`A005252(2*n)-A077419(2*n)`
-/

namespace A182899.P1239223413214048211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005252 (2 * n) - A077419 (2 * n)

end

end A182899.P1239223413214048211

namespace A182899

/-- `A005252(2*n)-A077419(2*n)` -/
def P1239223413214048211.Spec : Prop :=
  ∀ n, P1239223413214048211.a n = A182899 n

end A182899

