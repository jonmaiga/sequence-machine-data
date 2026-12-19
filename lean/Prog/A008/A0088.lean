import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C011
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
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
# A008800: Molien series for group [2,7]+ = 227.

The programs for A008800, the canonical program `A008800.P16371972847145756367` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008800 has offset 0).

The definition of A008800 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008800.P16371972847145756367

`ogf((1+x^8)/(1-2x^2+x^4-x^7+2x^9-x^11))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008800

/-- `ogf((1+x^8)/(1-2x^2+x^4-x^7+2x^9-x^11))` -/
def P16371972847145756367.Spec : Prop :=
  ∀ n, P16371972847145756367.a n = A008800 n

theorem P16371972847145756367.correct : P16371972847145756367.Spec := by
  intro n
  simp only [A008800]

end A008800

/-! ## A008800.P4216580120172005762

`∑[A008617(n)-A001057(n)]`
-/

namespace A008800.P4216580120172005762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 n - A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008800.P4216580120172005762

namespace A008800

/-- `∑[A008617(n)-A001057(n)]` -/
def P4216580120172005762.Spec : Prop :=
  ∀ n, P4216580120172005762.a n = A008800 n

end A008800

/-! ## A008800.P3133934654890782820

`∑[A008617(n)+∑[A038608(n)]]`
-/

namespace A008800.P3133934654890782820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008800.P3133934654890782820

namespace A008800

/-- `∑[A008617(n)+∑[A038608(n)]]` -/
def P3133934654890782820.Spec : Prop :=
  ∀ n, P3133934654890782820.a n = A008800 n

end A008800

/-! ## A008800.P4119386464630218552

`A008619(n)²-A194229(n+1)`
-/

namespace A008800.P4119386464630218552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n ^ 2 - A194229 (n + 1)

end

end A008800.P4119386464630218552

namespace A008800

/-- `A008619(n)²-A194229(n+1)` -/
def P4119386464630218552.Spec : Prop :=
  ∀ n, P4119386464630218552.a n = A008800 n

end A008800

/-! ## A008800.P8423650390047865852

`A065423(n+1)+A025764(n)-n`
-/

namespace A008800.P8423650390047865852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (n + 1) + (A025764 n - (n : ℤ))

end

end A008800.P8423650390047865852

namespace A008800

/-- `A065423(n+1)+A025764(n)-n` -/
def P8423650390047865852.Spec : Prop :=
  ∀ n, P8423650390047865852.a n = A008800 n

end A008800

/-! ## A008800.P9815981293319852182

`A025764(n)-A000035(n)*A008619(n)`
-/

namespace A008800.P9815981293319852182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025764 n - A000035 n * A008619 n

end

end A008800.P9815981293319852182

namespace A008800

/-- `A025764(n)-A000035(n)*A008619(n)` -/
def P9815981293319852182.Spec : Prop :=
  ∀ n, P9815981293319852182.a n = A008800 n

end A008800

/-! ## A008800.P5443314602889717198

`∑[A057358(n)]+n+1-A002378(A004526(n+1))`
-/

namespace A008800.P5443314602889717198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057358 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 1 : ℤ) - A002378 (A004526 (n + 1)).toNat)

end

end A008800.P5443314602889717198

namespace A008800

/-- `∑[A057358(n)]+n+1-A002378(A004526(n+1))` -/
def P5443314602889717198.Spec : Prop :=
  ∀ n, P5443314602889717198.a n = A008800 n

end A008800

/-! ## A008800.P9681358593917511153

`∑[A193356(n+1)-A057357(n+2)]`
-/

namespace A008800.P9681358593917511153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193356 (n + 1) - A057357 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008800.P9681358593917511153

namespace A008800

/-- `∑[A193356(n+1)-A057357(n+2)]` -/
def P9681358593917511153.Spec : Prop :=
  ∀ n, P9681358593917511153.a n = A008800 n

end A008800

/-! ## A008800.P1712665561527310391

`A128176(∑[n]+1)²-A057357(∑[n+1])`
-/

namespace A008800.P1712665561527310391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128176 (∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2 - A057357 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A008800.P1712665561527310391

namespace A008800

/-- `A128176(∑[n]+1)²-A057357(∑[n+1])` -/
def P1712665561527310391.Spec : Prop :=
  ∀ n, P1712665561527310391.a n = A008800 n

end A008800

/-! ## A008800.P2105841865576283002

`A008619(n)²-A057357(A253145(n))`
-/

namespace A008800.P2105841865576283002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n ^ 2 - A057357 (A253145 n).toNat

end

end A008800.P2105841865576283002

namespace A008800

/-- `A008619(n)²-A057357(A253145(n))` -/
def P2105841865576283002.Spec : Prop :=
  ∀ n, P2105841865576283002.a n = A008800 n

end A008800

/-!
# A008801: Molien series for group [2,8]+ = 228.

The programs for A008801, the canonical program `A008801.P8796358774188715248` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008801 has offset 0).

The definition of A008801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008801.P8796358774188715248

`ogf((1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8)/(1-x-x^2+x^3-x^8+x^9+x^10-x^11))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008801

/-- `ogf((1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8)/(1-x-x^2+x^3-x^8+x^9+x^10-x^11))` -/
def P8796358774188715248.Spec : Prop :=
  ∀ n, P8796358774188715248.a n = A008801 n

theorem P8796358774188715248.correct : P8796358774188715248.Spec := by
  intro n
  simp only [A008801]

end A008801

/-! ## A008801.P15140999886607481432

`∑[∑[A033999(n)*A168183(n+1)]]`
-/

namespace A008801.P15140999886607481432
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A168183 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008801.P15140999886607481432

namespace A008801

/-- `∑[∑[A033999(n)*A168183(n+1)]]` -/
def P15140999886607481432.Spec : Prop :=
  ∀ n, P15140999886607481432.a n = A008801 n

end A008801

/-! ## A008801.P6190127753963647329

`A130519(A123108(n))+A027656(n)`
-/

namespace A008801.P6190127753963647329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (A123108 n).toNat + A027656 n

end

end A008801.P6190127753963647329

namespace A008801

/-- `A130519(A123108(n))+A027656(n)` -/
def P6190127753963647329.Spec : Prop :=
  ∀ n, P6190127753963647329.a n = A008801 n

end A008801

/-! ## A008801.P10965943402668591876

`A008795(n)-A033436(A008619(n))`
-/

namespace A008801.P10965943402668591876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n - A033436 (A008619 n).toNat

end

end A008801.P10965943402668591876

namespace A008801

/-- `A008795(n)-A033436(A008619(n))` -/
def P10965943402668591876.Spec : Prop :=
  ∀ n, P10965943402668591876.a n = A008801 n

end A008801

/-! ## A008801.P12573194230101575178

`A130519(A168230(A028242(n)+A008619(n)))`
-/

namespace A008801.P12573194230101575178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (A168230 (A028242 n + A008619 n).toNat).toNat

end

end A008801.P12573194230101575178

namespace A008801

/-- `A130519(A168230(A028242(n)+A008619(n)))` -/
def P12573194230101575178.Spec : Prop :=
  ∀ n, P12573194230101575178.a n = A008801 n

end A008801

/-! ## A008801.P10942058906953716314

`A130519(A065164(n+2)-∑[and(1, n)])`
-/

namespace A008801.P10942058906953716314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (A065164 (n + 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A008801.P10942058906953716314

namespace A008801

/-- `A130519(A065164(n+2)-∑[and(1, n)])` -/
def P10942058906953716314.Spec : Prop :=
  ∀ n, P10942058906953716314.a n = A008801 n

end A008801

/-! ## A008801.P5235245193754819932

`∑[A002265(A142150(n))+A001057(n+1)]`
-/

namespace A008801.P5235245193754819932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A142150 n).toNat + A001057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008801.P5235245193754819932

namespace A008801

/-- `∑[A002265(A142150(n))+A001057(n+1)]` -/
def P5235245193754819932.Spec : Prop :=
  ∀ n, P5235245193754819932.a n = A008801 n

end A008801

/-! ## A008801.P4333603516999072014

`A001972(A004526(n))-A004526(A330602(n))`
-/

namespace A008801.P4333603516999072014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001972 (A004526 n).toNat - A004526 (A330602 n).toNat

end

end A008801.P4333603516999072014

namespace A008801

/-- `A001972(A004526(n))-A004526(A330602(n))` -/
def P4333603516999072014.Spec : Prop :=
  ∀ n, P4333603516999072014.a n = A008801 n

end A008801

/-! ## A008801.P8859062243950816312

`∑[∑[comp[9*n]/A010892(3*n)]]`
-/

namespace A008801.P8859062243950816312
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n

open Classical in
def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℚ) / (A010892 (3 * n) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008801.P8859062243950816312

namespace A008801

/-- `∑[∑[comp[9*n]/A010892(3*n)]]` -/
def P8859062243950816312.Spec : Prop :=
  ∀ n, P8859062243950816312.a n = (A008801 n : ℚ)

end A008801

/-! ## A008801.P6534516456959178516

`abs(∑[A001057(A008815(n))])`
-/

namespace A008801.P6534516456959178516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A008815 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A008801.P6534516456959178516

namespace A008801

/-- `abs(∑[A001057(A008815(n))])` -/
def P6534516456959178516.Spec : Prop :=
  ∀ n, P6534516456959178516.a n = A008801 n

end A008801

/-! ## A008801.P2502621513568683074

`A008795(n)-A057353(∑[A110514(n)])`
-/

namespace A008801.P2502621513568683074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n - A057353 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A008801.P2502621513568683074

namespace A008801

/-- `A008795(n)-A057353(∑[A110514(n)])` -/
def P2502621513568683074.Spec : Prop :=
  ∀ n, P2502621513568683074.a n = A008801 n

end A008801

/-!
# A008802: Molien series for group [2,9]+ = 229.

The programs for A008802, the canonical program `A008802.P18390517709985456111` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008802 has offset 0).

The definition of A008802 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008802.P18390517709985456111

`ogf((1+x^10)/(1-2x^2+x^4-x^9+2x^11-x^13))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008802

/-- `ogf((1+x^10)/(1-2x^2+x^4-x^9+2x^11-x^13))` -/
def P18390517709985456111.Spec : Prop :=
  ∀ n, P18390517709985456111.a n = A008802 n

theorem P18390517709985456111.correct : P18390517709985456111.Spec := by
  intro n
  simp only [A008802]

end A008802

/-! ## A008802.P8525404290087497442

`∑[A008618(n)-A001057(n)]`
-/

namespace A008802.P8525404290087497442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 n - A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008802.P8525404290087497442

namespace A008802

/-- `∑[A008618(n)-A001057(n)]` -/
def P8525404290087497442.Spec : Prop :=
  ∀ n, P8525404290087497442.a n = A008802 n

end A008802

/-! ## A008802.P14908835017903464155

`A025765(n)-∑[A001057(n)]`
-/

namespace A008802.P14908835017903464155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025765 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008802.P14908835017903464155

namespace A008802

/-- `A025765(n)-∑[A001057(n)]` -/
def P14908835017903464155.Spec : Prop :=
  ∀ n, P14908835017903464155.a n = A008802 n

end A008802

/-! ## A008802.P1154584169140569350

`A025765(n)+∑[∑[A038608(n)]]`
-/

namespace A008802.P1154584169140569350
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025765 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008802.P1154584169140569350

namespace A008802

/-- `A025765(n)+∑[∑[A038608(n)]]` -/
def P1154584169140569350.Spec : Prop :=
  ∀ n, P1154584169140569350.a n = A008802 n

end A008802

/-! ## A008802.P8806857553842723711

`∑[A008618(n)-Δ[A142150(n)]]`
-/

namespace A008802.P8806857553842723711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008802.P8806857553842723711

namespace A008802

/-- `∑[A008618(n)-Δ[A142150(n)]]` -/
def P8806857553842723711.Spec : Prop :=
  ∀ n, P8806857553842723711.a n = A008802 n

end A008802

/-! ## A008802.P1961584734466690235

`∑[A008618(n)]-A142150(n+1)`
-/

namespace A008802.P1961584734466690235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A142150 (n + 1)

end

end A008802.P1961584734466690235

namespace A008802

/-- `∑[A008618(n)]-A142150(n+1)` -/
def P1961584734466690235.Spec : Prop :=
  ∀ n, P1961584734466690235.a n = A008802 n

end A008802

/-! ## A008802.P7127405503480451048

`∑[A033183(2*n)-A001057(n)]`
-/

namespace A008802.P7127405503480451048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (2 * n) - A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008802.P7127405503480451048

namespace A008802

/-- `∑[A033183(2*n)-A001057(n)]` -/
def P7127405503480451048.Spec : Prop :=
  ∀ n, P7127405503480451048.a n = A008802 n

end A008802

/-! ## A008802.P7605634894883503751

`∑[A008618(n)]-A130507(2*n)`
-/

namespace A008802.P7605634894883503751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A130507 (2 * n)

end

end A008802.P7605634894883503751

namespace A008802

/-- `∑[A008618(n)]-A130507(2*n)` -/
def P7605634894883503751.Spec : Prop :=
  ∀ n, P7605634894883503751.a n = A008802 n

end A008802

/-! ## A008802.P1317767648043024187

`abs(∑[A001057(A008816(n))])`
-/

namespace A008802.P1317767648043024187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A008816 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A008802.P1317767648043024187

namespace A008802

/-- `abs(∑[A001057(A008816(n))])` -/
def P1317767648043024187.Spec : Prop :=
  ∀ n, P1317767648043024187.a n = A008802 n

end A008802

/-! ## A008802.P16681268469856388233

`A001057(n+1)²-A004523(A004523(∑[n+1]))`
-/

namespace A008802.P16681268469856388233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (n + 1) ^ 2 - A004523 (A004523 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A008802.P16681268469856388233

namespace A008802

/-- `A001057(n+1)²-A004523(A004523(∑[n+1]))` -/
def P16681268469856388233.Spec : Prop :=
  ∀ n, P16681268469856388233.a n = A008802 n

end A008802

/-! ## A008802.P9940801937290684886

`∑[A008618(n)-A307012(A001859(n))]`
-/

namespace A008802.P9940801937290684886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 n - A307012 (A001859 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008802.P9940801937290684886

namespace A008802

/-- `∑[A008618(n)-A307012(A001859(n))]` -/
def P9940801937290684886.Spec : Prop :=
  ∀ n, P9940801937290684886.a n = A008802 n

end A008802

/-!
# A008803: Molien series for group [2,10]+ = 2 2 10.

The programs for A008803, the canonical program `A008803.P6545994674811966108` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008803 has offset 0).

The definition of A008803 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008803.P6545994674811966108

`floor((11*(2*n+3)*(-1)^n+2*n²+6*n+79)/80)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008803

/-- `floor((11*(2*n+3)*(-1)^n+2*n²+6*n+79)/80)` -/
def P6545994674811966108.Spec : Prop :=
  ∀ n, P6545994674811966108.a n = A008803 n

theorem P6545994674811966108.correct : P6545994674811966108.Spec := by
  intro n
  simp only [A008803]

end A008803

/-! ## A008803.P2874180103614899371

`ogf((1+x^11)/(1-2x^2+x^4-x^10+2x^12-x^14))`
-/

namespace A008803.P2874180103614899371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [1, 0, -2, 0, 1, 0, 0, 0, 0, 0, -1, 0, 2, 0, -1] n

end

end A008803.P2874180103614899371

namespace A008803

/-- `ogf((1+x^11)/(1-2x^2+x^4-x^10+2x^12-x^14))` -/
def P2874180103614899371.Spec : Prop :=
  ∀ n, P2874180103614899371.a n = A008803 n

end A008803

/-! ## A008803.P8842322171448203672

`A008732(A004526(n))-A000217(n)%(n+1)`
-/

namespace A008803.P8842322171448203672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008732 (A004526 n).toNat - Int.tmod (A000217 n) (n + 1 : ℤ)

end

end A008803.P8842322171448203672

namespace A008803

/-- `A008732(A004526(n))-A000217(n)%(n+1)` -/
def P8842322171448203672.Spec : Prop :=
  ∀ n, P8842322171448203672.a n = A008803 n

end A008803

/-! ## A008803.P6370617859351480545

`A008732(A004526(n))-A000566(n+1)%(n+1)`
-/

namespace A008803.P6370617859351480545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008732 (A004526 n).toNat - Int.tmod (A000566 (n + 1)) (n + 1 : ℤ)

end

end A008803.P6370617859351480545

namespace A008803

/-- `A008732(A004526(n))-A000566(n+1)%(n+1)` -/
def P6370617859351480545.Spec : Prop :=
  ∀ n, P6370617859351480545.a n = A008803 n

end A008803

/-! ## A008803.P13054803120939347398

`A008732(A004526(n))-A005475(n+1)%(n+1)`
-/

namespace A008803.P13054803120939347398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008732 (A004526 n).toNat - Int.tmod (A005475 (n + 1)) (n + 1 : ℤ)

end

end A008803.P13054803120939347398

namespace A008803

/-- `A008732(A004526(n))-A005475(n+1)%(n+1)` -/
def P13054803120939347398.Spec : Prop :=
  ∀ n, P13054803120939347398.a n = A008803 n

end A008803

/-! ## A008803.P4377552213219465778

`A008732(A004526(n))-A005476(n+1)%(n+1)`
-/

namespace A008803.P4377552213219465778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008732 (A004526 n).toNat - Int.tmod (A005476 (n + 1)) (n + 1 : ℤ)

end

end A008803.P4377552213219465778

namespace A008803

/-- `A008732(A004526(n))-A005476(n+1)%(n+1)` -/
def P4377552213219465778.Spec : Prop :=
  ∀ n, P4377552213219465778.a n = A008803 n

end A008803

/-!
# A008804: Expansion of 1/((1-x)^2*(1-x^2)*(1-x^4)).

The programs for A008804, the canonical program `A008804.P13205831485394128185` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008804 has offset 0).

The definition of A008804 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))` (program `A008804.P13205831485394128185`, by `A008804.P13205831485394128185.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008804.P13205831485394128185

`ogf(1/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008804

/-- `ogf(1/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))` -/
def P13205831485394128185.Spec : Prop :=
  ∀ n, P13205831485394128185.a n = A008804 n

theorem P13205831485394128185.correct : P13205831485394128185.Spec := by
  intro n
  simp only [A008804]

end A008804

/-! ## A008804.P3148978433511863666

`floor((2*n^3+24*n²+n*(85+3*(-1)^n)+96)/96)`
-/

namespace A008804.P3148978433511863666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n ^ 3 + 24 * n ^ 2 : ℤ) + (n : ℤ) * (85 + 3 * (-1) ^ n) + 96 : ℚ) / 96⌋

end

end A008804.P3148978433511863666

namespace A008804

/-- `floor((2*n^3+24*n²+n*(85+3*(-1)^n)+96)/96)` -/
def P3148978433511863666.Spec : Prop :=
  ∀ n, P3148978433511863666.a n = A008804 n

end A008804

/-! ## A008804.P15970946317450988891

`∑[floor((or(1, n)+3)²/16)]`
-/

namespace A008804.P15970946317450988891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.lor 1 n + 3) ^ 2 : ℚ) / 16⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P15970946317450988891

namespace A008804

/-- `∑[floor((or(1, n)+3)²/16)]` -/
def P15970946317450988891.Spec : Prop :=
  ∀ n, P15970946317450988891.a n = A008804 n

end A008804

/-! ## A008804.P10534367573676193741

`∑[round((or(1, n)+3)²/16)]`
-/

namespace A008804.P10534367573676193741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((Nat.lor 1 n + 3) ^ 2 : ℚ) / 16)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P10534367573676193741

namespace A008804

/-- `∑[round((or(1, n)+3)²/16)]` -/
def P10534367573676193741.Spec : Prop :=
  ∀ n, P10534367573676193741.a n = A008804 n

end A008804

/-! ## A008804.P10150136769781474582

`∑[floor((n-∑[gcd(2, n)])²/4)]`
-/

namespace A008804.P10150136769781474582
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)) ^ 2 : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P10150136769781474582

namespace A008804

/-- `∑[floor((n-∑[gcd(2, n)])²/4)]` -/
def P10150136769781474582.Spec : Prop :=
  ∀ n, P10150136769781474582.a n = A008804 n

end A008804

/-! ## A008804.P7529531957835459837

`∑[∑[char[4*n]]+a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A008804.P7529531957835459837
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P7529531957835459837

namespace A008804

/-- `∑[∑[char[4*n]]+a(n-2)]` -/
def P7529531957835459837.Spec : Prop :=
  ∀ n, (P7529531957835459837.a n : ℤ) = A008804 n

end A008804

/-! ## A008804.P5865365785243366647

`∑[floor(∑[1/2-a(n-1)]²)]` with `a(0)=1, a(1)=0`
-/

namespace A008804.P5865365785243366647
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  (1 : ℚ) / 2 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(∑ j ∈ Finset.range (n + 1), f2 j) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P5865365785243366647

namespace A008804

/-- `∑[floor(∑[1/2-a(n-1)]²)]` -/
def P5865365785243366647.Spec : Prop :=
  ∀ n, P5865365785243366647.a n = A008804 n

end A008804

/-! ## A008804.P8605334090722568504

`∑[comp[5*n]-n]+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A008804.P8605334090722568504
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A008804.P8605334090722568504

namespace A008804

/-- `∑[comp[5*n]-n]+a(n-2)` -/
def P8605334090722568504.Spec : Prop :=
  ∀ n, P8605334090722568504.a n = A008804 n

end A008804

/-! ## A008804.P16480980241528923079

`∑[A008642(n)]`
-/

namespace A008804.P16480980241528923079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P16480980241528923079

namespace A008804

/-- `∑[A008642(n)]` -/
def P16480980241528923079.Spec : Prop :=
  ∀ n, P16480980241528923079.a n = A008804 n

end A008804

/-! ## A008804.P17608838946792764413

`∑[A361202(or(1, n))]`
-/

namespace A008804.P17608838946792764413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361202 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P17608838946792764413

namespace A008804

/-- `∑[A361202(or(1, n))]` -/
def P17608838946792764413.Spec : Prop :=
  ∀ n, P17608838946792764413.a n = A008804 n

end A008804

/-! ## A008804.P11807128963754880075

`∑[A087811(1+floor(n/2))]`
-/

namespace A008804.P11807128963754880075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087811 (1 + ⌊(n : ℚ) / 2⌋).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008804.P11807128963754880075

namespace A008804

/-- `∑[A087811(1+floor(n/2))]` -/
def P11807128963754880075.Spec : Prop :=
  ∀ n, P11807128963754880075.a n = A008804 n

end A008804

/-! ## A008804.P5991411522473499022

`A064412(n+1)-∑[∑[lcm(2, n)+n]]`
-/

namespace A008804.P5991411522473499022
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064412 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A008804.P5991411522473499022

namespace A008804

/-- `A064412(n+1)-∑[∑[lcm(2, n)+n]]` -/
def P5991411522473499022.Spec : Prop :=
  ∀ n, P5991411522473499022.a n = A008804 n

end A008804

/-! ## A008804.P869327943846153864

`A000601(n)-A026810(n+1)`
-/

namespace A008804.P869327943846153864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000601 n - A026810 (n + 1)

end

end A008804.P869327943846153864

namespace A008804

/-- `A000601(n)-A026810(n+1)` -/
def P869327943846153864.Spec : Prop :=
  ∀ n, P869327943846153864.a n = A008804 n

end A008804

/-! ## A008804.P1662487547364993144

`A064412(n+1)-A212967(n)`
-/

namespace A008804.P1662487547364993144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064412 (n + 1) - A212967 n

end

end A008804.P1662487547364993144

namespace A008804

/-- `A064412(n+1)-A212967(n)` -/
def P1662487547364993144.Spec : Prop :=
  ∀ n, P1662487547364993144.a n = A008804 n

end A008804

/-! ## A008804.P6144141541316244081

`∑[A001399(n)]-A026810(n+1)`
-/

namespace A008804.P6144141541316244081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A026810 (n + 1)

end

end A008804.P6144141541316244081

namespace A008804

/-- `∑[A001399(n)]-A026810(n+1)` -/
def P6144141541316244081.Spec : Prop :=
  ∀ n, P6144141541316244081.a n = A008804 n

end A008804

/-! ## A008804.P7811222007629548432

`A005232(n)+A002620(A008619(n+1))`
-/

namespace A008804.P7811222007629548432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005232 n + A002620 (A008619 (n + 1)).toNat

end

end A008804.P7811222007629548432

namespace A008804

/-- `A005232(n)+A002620(A008619(n+1))` -/
def P7811222007629548432.Spec : Prop :=
  ∀ n, P7811222007629548432.a n = A008804 n

end A008804

/-! ## A008804.P12963021487314207994

`A165188(n+1)+A251260(n)-A254594(n)`
-/

namespace A008804.P12963021487314207994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165188 (n + 1) + (A251260 n - A254594 n)

end

end A008804.P12963021487314207994

namespace A008804

/-- `A165188(n+1)+A251260(n)-A254594(n)` -/
def P12963021487314207994.Spec : Prop :=
  ∀ n, P12963021487314207994.a n = A008804 n

end A008804

/-! ## A008804.P569887243055855111

`A251260(n)+A254707(n)-A165188(n+1)`
-/

namespace A008804.P569887243055855111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251260 n + (A254707 n - A165188 (n + 1))

end

end A008804.P569887243055855111

namespace A008804

/-- `A251260(n)+A254707(n)-A165188(n+1)` -/
def P569887243055855111.Spec : Prop :=
  ∀ n, P569887243055855111.a n = A008804 n

end A008804

/-! ## A008804.P8127311093858782278

`A000601(n+1)+A002621(n)-A002621(n+1)`
-/

namespace A008804.P8127311093858782278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000601 (n + 1) + (A002621 n - A002621 (n + 1))

end

end A008804.P8127311093858782278

namespace A008804

/-- `A000601(n+1)+A002621(n)-A002621(n+1)` -/
def P8127311093858782278.Spec : Prop :=
  ∀ n, P8127311093858782278.a n = A008804 n

end A008804

/-! ## A008804.P7144553759601243923

`A000601(n+1)-A001400(n+1)`
-/

namespace A008804.P7144553759601243923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000601 (n + 1) - A001400 (n + 1)

end

end A008804.P7144553759601243923

namespace A008804

/-- `A000601(n+1)-A001400(n+1)` -/
def P7144553759601243923.Spec : Prop :=
  ∀ n, P7144553759601243923.a n = A008804 n

end A008804

/-!
# A008805: Triangular numbers repeated.

The programs for A008805, the canonical program `A008805.P1560584299711762519` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008805 has offset 0).

The definition of A008805 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008805.P4581791793024908798

`C(floor(n/2)+2, 2)`
-/

namespace A008805.P4581791793024908798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2

end

end A008805.P4581791793024908798

namespace A008805

/-- `C(floor(n/2)+2, 2)` -/
def P4581791793024908798.Spec : Prop :=
  ∀ n, (P4581791793024908798.a n : ℤ) = A008805 n

end A008805

/-! ## A008805.P11596441222617184019

`ogf(1/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A008805.P11596441222617184019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -2, 2, 1, -1] n

end

end A008805.P11596441222617184019

namespace A008805

/-- `ogf(1/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P11596441222617184019.Spec : Prop :=
  ∀ n, P11596441222617184019.a n = A008805 n

/-- Found by the tactic `generating_function`. -/
theorem P11596441222617184019.correct : P11596441222617184019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008805, Nat.add_sub_cancel, A008805.P11596441222617184019.a, A008805.P1560584299711762519.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A008805

/-! ## A008805.P4131372105791210158

`1/2*floor((n+2)/2)*(floor((n+2)/2)+1)`
-/

namespace A008805.P4131372105791210158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (⌊(n + 2 : ℚ) / 2⌋ : ℚ) * (⌊(n + 2 : ℚ) / 2⌋ + 1 : ℚ)

end

end A008805.P4131372105791210158

namespace A008805

/-- `1/2*floor((n+2)/2)*(floor((n+2)/2)+1)` -/
def P4131372105791210158.Spec : Prop :=
  ∀ n, P4131372105791210158.a n = (A008805 n : ℚ)

end A008805

/-! ## A008805.P1560584299711762519

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3, a(4)=6`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008805

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P1560584299711762519.Spec : Prop :=
  ∀ n, P1560584299711762519.a n = A008805 n

theorem P1560584299711762519.correct : P1560584299711762519.Spec := by
  intro n
  simp only [A008805]

end A008805

/-! ## A008805.P18281794068990213505

`A000217(A008619(n))`
-/

namespace A008805.P18281794068990213505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A008619 n).toNat

end

end A008805.P18281794068990213505

namespace A008805

/-- `A000217(A008619(n))` -/
def P18281794068990213505.Spec : Prop :=
  ∀ n, P18281794068990213505.a n = A008805 n

end A008805

/-! ## A008805.P17413081376452557199

`A002620(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A008805.P17413081376452557199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002620 (n + 2) - a (n - 1)

end

end A008805.P17413081376452557199

namespace A008805

/-- `A002620(n+2)-a(n-1)` -/
def P17413081376452557199.Spec : Prop :=
  ∀ n, P17413081376452557199.a n = A008805 n

end A008805

/-! ## A008805.P6710773926938323374

`A142150(n+2)+a(n-1)` with `a(0)=1`
-/

namespace A008805.P6710773926938323374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A142150 (n + 2) + a (n - 1)

end

end A008805.P6710773926938323374

namespace A008805

/-- `A142150(n+2)+a(n-1)` -/
def P6710773926938323374.Spec : Prop :=
  ∀ n, P6710773926938323374.a n = A008805 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6710773926938323374.correct : P6710773926938323374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008805] [A008805.P6710773926938323374.a, A008805.P1560584299711762519.a] [A142150, A142150.P17187063318547882225.a]

end A008805

/-! ## A008805.P12535572778123568471

`A004125(n+3)-A049798(n+2)`
-/

namespace A008805.P12535572778123568471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (n + 3) - A049798 (n + 2)

end

end A008805.P12535572778123568471

namespace A008805

/-- `A004125(n+3)-A049798(n+2)` -/
def P12535572778123568471.Spec : Prop :=
  ∀ n, P12535572778123568471.a n = A008805 n

end A008805

/-! ## A008805.P15241653333487686429

`A000217(n+3)/2-A135276(n+3)/2`
-/

namespace A008805.P15241653333487686429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (n + 3) : ℚ) / 2 - (A135276 (n + 3) : ℚ) / 2

end

end A008805.P15241653333487686429

namespace A008805

/-- `A000217(n+3)/2-A135276(n+3)/2` -/
def P15241653333487686429.Spec : Prop :=
  ∀ n, P15241653333487686429.a n = (A008805 n : ℚ)

end A008805

/-! ## A008805.P12378099756936829603

`∑{#}[floor((n+2)/2)-1, #+1]`
-/

namespace A008805.P12378099756936829603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1)

end

end A008805.P12378099756936829603

namespace A008805

/-- `∑{#}[floor((n+2)/2)-1, #+1]` -/
def P12378099756936829603.Spec : Prop :=
  ∀ n, (P12378099756936829603.a n : ℤ) = A008805 n

end A008805

/-! ## A008805.P616393777394408444

`floor(or(1, n+2)²/8)`
-/

namespace A008805.P616393777394408444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 (n + 2) ^ 2 : ℚ) / 8⌋

end

end A008805.P616393777394408444

namespace A008805

/-- `floor(or(1, n+2)²/8)` -/
def P616393777394408444.Spec : Prop :=
  ∀ n, P616393777394408444.a n = A008805 n

end A008805

/-! ## A008805.P14372354878552132943

`round(or(1, n+2)²/8)`
-/

namespace A008805.P14372354878552132943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 1 (n + 2) ^ 2 : ℚ) / 8)

end

end A008805.P14372354878552132943

namespace A008805

/-- `round(or(1, n+2)²/8)` -/
def P14372354878552132943.Spec : Prop :=
  ∀ n, P14372354878552132943.a n = A008805 n

end A008805

/-! ## A008805.P1037169213808847146

`∑[∑[n+1]%(n+2)]`
-/

namespace A008805.P1037169213808847146
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008805.P1037169213808847146

namespace A008805

/-- `∑[∑[n+1]%(n+2)]` -/
def P1037169213808847146.Spec : Prop :=
  ∀ n, (P1037169213808847146.a n : ℤ) = A008805 n

end A008805

/-! ## A008805.P6728508838591260992

`∑[or(1, n)-gcd(n, ∑[n])]`
-/

namespace A008805.P6728508838591260992
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008805.P6728508838591260992

namespace A008805

/-- `∑[or(1, n)-gcd(n, ∑[n])]` -/
def P6728508838591260992.Spec : Prop :=
  ∀ n, P6728508838591260992.a n = A008805 n

end A008805

/-! ## A008805.P16609718415901727244

`∑[∑[∑[ogf(1/(1+2x+x^2))]]]`
-/

namespace A008805.P16609718415901727244
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008805.P16609718415901727244

namespace A008805

/-- `∑[∑[∑[ogf(1/(1+2x+x^2))]]]` -/
def P16609718415901727244.Spec : Prop :=
  ∀ n, P16609718415901727244.a n = A008805 n

end A008805

/-! ## A008805.P4862235484904673396

`∑[floor((lcm(2, n+1)-n)/2)]`
-/

namespace A008805.P4862235484904673396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.lcm 2 (n + 1) : ℤ) - (n : ℤ) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008805.P4862235484904673396

namespace A008805

/-- `∑[floor((lcm(2, n+1)-n)/2)]` -/
def P4862235484904673396.Spec : Prop :=
  ∀ n, P4862235484904673396.a n = A008805 n

end A008805

/-! ## A008805.P945142797759534038

`∑[(n+2)*and(1, n+1)/2]`
-/

namespace A008805.P945142797759534038
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((Nat.land 1 (n + 1) : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008805.P945142797759534038

namespace A008805

/-- `∑[(n+2)*and(1, n+1)/2]` -/
def P945142797759534038.Spec : Prop :=
  ∀ n, P945142797759534038.a n = (A008805 n : ℚ)

end A008805

/-! ## A008805.P4907141962624194241

`∑[lcm(n+2, and(1, n+1))/2]`
-/

namespace A008805.P4907141962624194241
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 2) (Nat.land 1 (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008805.P4907141962624194241

namespace A008805

/-- `∑[lcm(n+2, and(1, n+1))/2]` -/
def P4907141962624194241.Spec : Prop :=
  ∀ n, P4907141962624194241.a n = (A008805 n : ℚ)

end A008805

/-! ## A008805.P10471026266646364354

`∑[∑[(-1)^n]]+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A008805.P10471026266646364354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A008805.P10471026266646364354

namespace A008805

/-- `∑[∑[(-1)^n]]+a(n-2)` -/
def P10471026266646364354.Spec : Prop :=
  ∀ n, P10471026266646364354.a n = A008805 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10471026266646364354.correct : P10471026266646364354.Spec := by
  sequence_tactic Tactics.keepers_merged [A008805] [A008805.P10471026266646364354.f2, A008805.P10471026266646364354.f1, A008805.P10471026266646364354.a, A008805.P1560584299711762519.a] []

end A008805

/-! ## A008805.P14813743262253738547

`floor(a(n-2)+n/2+1)` with `a(0)=1, a(1)=1`
-/

namespace A008805.P14813743262253738547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊(a (n - 2) : ℚ) + ((n : ℚ) / 2 + 1)⌋

end

end A008805.P14813743262253738547

namespace A008805

/-- `floor(a(n-2)+n/2+1)` -/
def P14813743262253738547.Spec : Prop :=
  ∀ n, P14813743262253738547.a n = A008805 n

end A008805

/-!
# A008806: Expansion of (1+x^3)/((1-x^2)^2*(1-x^3)).

The programs for A008806, the canonical program `A008806.P17122215986502449600` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008806 has offset 0).

The definition of A008806 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^3)/(1-2x^2-x^3+x^4+2x^5-x^7))` (program `A008806.P17122215986502449600`, by `A008806.P17122215986502449600.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008806.P8304632406105929369

`ogf((1-x+x^2)/(1-x-x^2+x^4+x^5-x^6))`
-/

namespace A008806.P8304632406105929369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -1, -1, 0, 1, 1, -1] n

end

end A008806.P8304632406105929369

namespace A008806

/-- `ogf((1-x+x^2)/(1-x-x^2+x^4+x^5-x^6))` -/
def P8304632406105929369.Spec : Prop :=
  ∀ n, P8304632406105929369.a n = A008806 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8304632406105929369.correct : P8304632406105929369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008806, Nat.add_sub_cancel, A008806.P8304632406105929369.a, A008806.P17122215986502449600.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, 1] [1, -1, -1, 0, 1, 1, -1] [1, 1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008806

/-! ## A008806.P17122215986502449600

`ogf((1+x^3)/(1-2x^2-x^3+x^4+2x^5-x^7))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008806

/-- `ogf((1+x^3)/(1-2x^2-x^3+x^4+2x^5-x^7))` -/
def P17122215986502449600.Spec : Prop :=
  ∀ n, P17122215986502449600.a n = A008806 n

theorem P17122215986502449600.correct : P17122215986502449600.Spec := by
  intro n
  simp only [A008806]

end A008806

/-! ## A008806.P4488582981190242321

`floor((6*n²+24*n+61+27*(-1)^n)/72)`
-/

namespace A008806.P4488582981190242321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((6 * n ^ 2 + 24 * n + 61 : ℤ) + 27 * (-1) ^ n : ℚ) / 72⌋

end

end A008806.P4488582981190242321

namespace A008806

/-- `floor((6*n²+24*n+61+27*(-1)^n)/72)` -/
def P4488582981190242321.Spec : Prop :=
  ∀ n, P4488582981190242321.a n = A008806 n

end A008806

/-! ## A008806.P230925367175735197

`a(n-1)+a(n-2)-a(n-4)-a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2, a(4)=3, a(5)=4`
-/

namespace A008806.P230925367175735197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2, 3, 4] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 4) - a (n - 5) + a (n - 6)

end

end A008806.P230925367175735197

namespace A008806

/-- `a(n-1)+a(n-2)-a(n-4)-a(n-5)+a(n-6)` -/
def P230925367175735197.Spec : Prop :=
  ∀ n, P230925367175735197.a n = A008806 n

/-- Found by the tactic `generating_function`. -/
theorem P230925367175735197.correct : P230925367175735197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008806, Nat.add_sub_cancel, A008806.P230925367175735197.a, A008806.P17122215986502449600.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008806

/-! ## A008806.P14310856792027670591

`(16*A131713(n)+29+24*n+6*n²+27*(-1)^n)/72`
-/

namespace A008806.P14310856792027670591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * A131713 n + 29 + (24 * n : ℤ) + (6 * n ^ 2 : ℤ) + 27 * (-1) ^ n : ℚ) / 72

end

end A008806.P14310856792027670591

namespace A008806

/-- `(16*A131713(n)+29+24*n+6*n²+27*(-1)^n)/72` -/
def P14310856792027670591.Spec : Prop :=
  ∀ n, P14310856792027670591.a n = (A008806 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14310856792027670591.correct : P14310856792027670591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008806, Nat.add_sub_cancel, A008806.P14310856792027670591.a, A008806.P17122215986502449600.a, A131713, A131713.P14902708299758432573.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008806

/-! ## A008806.P6561581827538276594

`floor(∑[n/3-floor(a(n-1))])` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A008806.P6561581827538276594
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℚ) / 3 - (⌊f1 (n - 1)⌋ : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A008806.P6561581827538276594

namespace A008806

/-- `floor(∑[n/3-floor(a(n-1))])` -/
def P6561581827538276594.Spec : Prop :=
  ∀ n, P6561581827538276594.a n = A008806 n

end A008806

/-! ## A008806.P1589937894235518205

`ceil(∑[(n+1)/3]-a(n-1))` with `a(0)=1`
-/

namespace A008806.P1589937894235518205
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j - (a (n - 1) : ℚ)⌉

end

end A008806.P1589937894235518205

namespace A008806

/-- `ceil(∑[(n+1)/3]-a(n-1))` -/
def P1589937894235518205.Spec : Prop :=
  ∀ n, P1589937894235518205.a n = A008806 n

end A008806

/-! ## A008806.P11315124501053155810

`round(∑[n+1]/3)+char[3*n]-a(n-1)` with `a(0)=1`
-/

namespace A008806.P11315124501053155810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3) + (((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 1))

end

end A008806.P11315124501053155810

namespace A008806

/-- `round(∑[n+1]/3)+char[3*n]-a(n-1)` -/
def P11315124501053155810.Spec : Prop :=
  ∀ n, P11315124501053155810.a n = A008806 n

end A008806

/-! ## A008806.P4477250678202344418

`∑[n-a(n-1)-a(n-2)]-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A008806.P4477250678202344418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  (n : ℤ) - f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A008806.P4477250678202344418

namespace A008806

/-- `∑[n-a(n-1)-a(n-2)]-a(n-1)` -/
def P4477250678202344418.Spec : Prop :=
  ∀ n, P4477250678202344418.a n = A008806 n

end A008806

/-! ## A008806.P2459788084727444826

`∑[A008611(n)-a(n-1)]` with `a(0)=1`
-/

namespace A008806.P2459788084727444826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A008611 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008806.P2459788084727444826

namespace A008806

/-- `∑[A008611(n)-a(n-1)]` -/
def P2459788084727444826.Spec : Prop :=
  ∀ n, P2459788084727444826.a n = A008806 n

end A008806

/-! ## A008806.P16633913048027928388

`A058212(n)-a(n-1)+n` with `a(0)=1`
-/

namespace A008806.P16633913048027928388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A058212 n - a (n - 1) + (n : ℤ)

end

end A008806.P16633913048027928388

namespace A008806

/-- `A058212(n)-a(n-1)+n` -/
def P16633913048027928388.Spec : Prop :=
  ∀ n, P16633913048027928388.a n = A008806 n

end A008806

/-! ## A008806.P13918644669509030089

`∑[n+1-a(n-1)-A302402(n)]` with `a(0)=1`
-/

namespace A008806.P13918644669509030089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 1 : ℤ) - f1 (n - 1) - A302402 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008806.P13918644669509030089

namespace A008806

/-- `∑[n+1-a(n-1)-A302402(n)]` -/
def P13918644669509030089.Spec : Prop :=
  ∀ n, P13918644669509030089.a n = A008806 n

end A008806

/-! ## A008806.P11384729957137662519

`A069905(n)+A051275(n)`
-/

namespace A008806.P11384729957137662519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 n + A051275 n

end

end A008806.P11384729957137662519

namespace A008806

/-- `A069905(n)+A051275(n)` -/
def P11384729957137662519.Spec : Prop :=
  ∀ n, P11384729957137662519.a n = A008806 n

end A008806

/-! ## A008806.P5870779054841096471

`A117573(n)-A001840(n)`
-/

namespace A008806.P5870779054841096471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117573 n - A001840 n

end

end A008806.P5870779054841096471

namespace A008806

/-- `A117573(n)-A001840(n)` -/
def P5870779054841096471.Spec : Prop :=
  ∀ n, P5870779054841096471.a n = A008806 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5870779054841096471.correct : P5870779054841096471.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008806, Nat.add_sub_cancel, A008806.P5870779054841096471.a, A008806.P17122215986502449600.a, A001840, A001840.P3786168868741047916.a, A117573, A117573.P15760872837452754199.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 2] [1, -1, -1, 0, 1, 1, -1] [1, 1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1] [1, -2, 1, -1, 2, -1] [1, 2, 1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008806

/-! ## A008806.P18182920021676607886

`A208994(n)-A004652(n)`
-/

namespace A008806.P18182920021676607886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208994 n - A004652 n

end

end A008806.P18182920021676607886

namespace A008806

/-- `A208994(n)-A004652(n)` -/
def P18182920021676607886.Spec : Prop :=
  ∀ n, P18182920021676607886.a n = A008806 n

end A008806

/-! ## A008806.P2246907831911247088

`A128012(n)-A236337(n)`
-/

namespace A008806.P2246907831911247088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128012 n - A236337 n

end

end A008806.P2246907831911247088

namespace A008806

/-- `A128012(n)-A236337(n)` -/
def P2246907831911247088.Spec : Prop :=
  ∀ n, P2246907831911247088.a n = A008806 n

end A008806

/-! ## A008806.P11206877565278981853

`A103221(n)+∑[A008615(n)]`
-/

namespace A008806.P11206877565278981853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008806.P11206877565278981853

namespace A008806

/-- `A103221(n)+∑[A008615(n)]` -/
def P11206877565278981853.Spec : Prop :=
  ∀ n, P11206877565278981853.a n = A008806 n

end A008806

/-! ## A008806.P17078577913730245914

`A103221(n)+A069905(n+1)`
-/

namespace A008806.P17078577913730245914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 n + A069905 (n + 1)

end

end A008806.P17078577913730245914

namespace A008806

/-- `A103221(n)+A069905(n+1)` -/
def P17078577913730245914.Spec : Prop :=
  ∀ n, P17078577913730245914.a n = A008806 n

end A008806

/-! ## A008806.P4026354359397792825

`A001399(n)-A008615(n+1)`
-/

namespace A008806.P4026354359397792825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n - A008615 (n + 1)

end

end A008806.P4026354359397792825

namespace A008806

/-- `A001399(n)-A008615(n+1)` -/
def P4026354359397792825.Spec : Prop :=
  ∀ n, P4026354359397792825.a n = A008806 n

end A008806

/-! ## A008806.P3730543931822757891

`A008748(n)+A060022(n)-1`
-/

namespace A008806.P3730543931822757891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008748 n + (A060022 n - 1)

end

end A008806.P3730543931822757891

namespace A008806

/-- `A008748(n)+A060022(n)-1` -/
def P3730543931822757891.Spec : Prop :=
  ∀ n, P3730543931822757891.a n = A008806 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3730543931822757891.correct : P3730543931822757891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008806, Nat.add_sub_cancel, A008806.P3730543931822757891.a, A008806.P17122215986502449600.a, A008748, A008748.P11032146120003319318.a, A060022, A060022.P13619616995000884053.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 0, 0, 1] [1, -1, -1, 0, 1, 1, -1] [1, 1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008806

/-!
# A008807: Expansion of (1+x^5)/((1-x^2)^2*(1-x^5)).

The programs for A008807, the canonical program `A008807.P11270776434830338931` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008807 has offset 0).

The definition of A008807 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^5)/(1-2x^2+x^4-x^5+2x^7-x^9))` (program `A008807.P11270776434830338931`, by `A008807.P11270776434830338931.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008807.P11270776434830338931

`ogf((1+x^5)/(1-2x^2+x^4-x^5+2x^7-x^9))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008807

/-- `ogf((1+x^5)/(1-2x^2+x^4-x^5+2x^7-x^9))` -/
def P11270776434830338931.Spec : Prop :=
  ∀ n, P11270776434830338931.a n = A008807 n

theorem P11270776434830338931.correct : P11270776434830338931.Spec := by
  intro n
  simp only [A008807]

end A008807

/-! ## A008807.P17314107794303864478

`ceil(∑[(n+1)/5])-a(n-1)` with `a(0)=1`
-/

namespace A008807.P17314107794303864478
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 5

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ - a (n - 1)

end

end A008807.P17314107794303864478

namespace A008807

/-- `ceil(∑[(n+1)/5])-a(n-1)` -/
def P17314107794303864478.Spec : Prop :=
  ∀ n, P17314107794303864478.a n = A008807 n

end A008807

/-! ## A008807.P12614858176471427968

`floor((∑[n+1]+4)/5-a(n-1))` with `a(0)=1`
-/

namespace A008807.P12614858176471427968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 4 : ℕ) : ℚ) / 5 - (a (n - 1) : ℚ)⌋

end

end A008807.P12614858176471427968

namespace A008807

/-- `floor((∑[n+1]+4)/5-a(n-1))` -/
def P12614858176471427968.Spec : Prop :=
  ∀ n, P12614858176471427968.a n = A008807 n

end A008807

/-! ## A008807.P1344852381655085846

`abs(∑[∑[A008812(n)/(-1)^n]])`
-/

namespace A008807.P1344852381655085846
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008812 n : ℚ) / ((-1) ^ n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A008807.P1344852381655085846

namespace A008807

/-- `abs(∑[∑[A008812(n)/(-1)^n]])` -/
def P1344852381655085846.Spec : Prop :=
  ∀ n, P1344852381655085846.a n = (A008807 n : ℚ)

end A008807

/-! ## A008807.P18389698866467350670

`∑[A194509(n+1)-a(n-1)]` with `a(0)=1`
-/

namespace A008807.P18389698866467350670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A194509 (n + 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008807.P18389698866467350670

namespace A008807

/-- `∑[A194509(n+1)-a(n-1)]` -/
def P18389698866467350670.Spec : Prop :=
  ∀ n, P18389698866467350670.a n = A008807 n

end A008807

/-! ## A008807.P3205064103203431899

`A186386(n+1)-(a(n-1)+n)` with `a(0)=1`
-/

namespace A008807.P3205064103203431899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A186386 (n + 1) - (a (n - 1) + (n : ℤ))

end

end A008807.P3205064103203431899

namespace A008807

/-- `A186386(n+1)-(a(n-1)+n)` -/
def P3205064103203431899.Spec : Prop :=
  ∀ n, P3205064103203431899.a n = A008807 n

end A008807

/-! ## A008807.P16346830448144693331

`2*A008720(n)-A027656(n)`
-/

namespace A008807.P16346830448144693331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008720 n - A027656 n

end

end A008807.P16346830448144693331

namespace A008807

/-- `2*A008720(n)-A027656(n)` -/
def P16346830448144693331.Spec : Prop :=
  ∀ n, P16346830448144693331.a n = A008807 n

end A008807

/-! ## A008807.P12451329943851449767

`A027656(n)+A005843(A008720(n)-A027656(n))`
-/

namespace A008807.P12451329943851449767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n + A005843 (A008720 n - A027656 n).toNat

end

end A008807.P12451329943851449767

namespace A008807

/-- `A027656(n)+A005843(A008720(n)-A027656(n))` -/
def P12451329943851449767.Spec : Prop :=
  ∀ n, P12451329943851449767.a n = A008807 n

end A008807

/-! ## A008807.P9622915237322932601

`A005843(A008720(n))-A027656(n)`
-/

namespace A008807.P9622915237322932601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008720 n).toNat - A027656 n

end

end A008807.P9622915237322932601

namespace A008807

/-- `A005843(A008720(n))-A027656(n)` -/
def P9622915237322932601.Spec : Prop :=
  ∀ n, P9622915237322932601.a n = A008807 n

end A008807

/-! ## A008807.P9351317010764464700

`A002266(A000096(n))+1-a(n-1)` with `a(0)=1`
-/

namespace A008807.P9351317010764464700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002266 (A000096 n).toNat + (1 - a (n - 1))

end

end A008807.P9351317010764464700

namespace A008807

/-- `A002266(A000096(n))+1-a(n-1)` -/
def P9351317010764464700.Spec : Prop :=
  ∀ n, P9351317010764464700.a n = A008807 n

end A008807

/-! ## A008807.P4339662730635107219

`A024000(a(n-1))+A002266(A000096(n))` with `a(0)=1`
-/

namespace A008807.P4339662730635107219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024000 (a (n - 1)).toNat + A002266 (A000096 n).toNat

end

end A008807.P4339662730635107219

namespace A008807

/-- `A024000(a(n-1))+A002266(A000096(n))` -/
def P4339662730635107219.Spec : Prop :=
  ∀ n, P4339662730635107219.a n = A008807 n

end A008807

/-!
# A008808: Expansion of (1+x^7)/((1-x^2)^2*(1-x^7)).

The programs for A008808, the canonical program `A008808.P5934461052425247451` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008808 has offset 0).

The definition of A008808 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^7)/(1-2x^2+x^4-x^7+2x^9-x^11))` (program `A008808.P5934461052425247451`, by `A008808.P5934461052425247451.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008808.P5934461052425247451

`ogf((1+x^7)/(1-2x^2+x^4-x^7+2x^9-x^11))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008808

/-- `ogf((1+x^7)/(1-2x^2+x^4-x^7+2x^9-x^11))` -/
def P5934461052425247451.Spec : Prop :=
  ∀ n, P5934461052425247451.a n = A008808 n

theorem P5934461052425247451.correct : P5934461052425247451.Spec := by
  intro n
  simp only [A008808]

end A008808

/-! ## A008808.P5493521267305173851

`2*A008721(n)-A027656(n)`
-/

namespace A008808.P5493521267305173851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008721 n - A027656 n

end

end A008808.P5493521267305173851

namespace A008808

/-- `2*A008721(n)-A027656(n)` -/
def P5493521267305173851.Spec : Prop :=
  ∀ n, P5493521267305173851.a n = A008808 n

end A008808

/-! ## A008808.P12504934508960341746

`A027656(n)+A005843(A008721(n)-A027656(n))`
-/

namespace A008808.P12504934508960341746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n + A005843 (A008721 n - A027656 n).toNat

end

end A008808.P12504934508960341746

namespace A008808

/-- `A027656(n)+A005843(A008721(n)-A027656(n))` -/
def P12504934508960341746.Spec : Prop :=
  ∀ n, P12504934508960341746.a n = A008808 n

end A008808

/-! ## A008808.P5241830612159983547

`A005843(A008721(n))-A027656(n)`
-/

namespace A008808.P5241830612159983547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008721 n).toNat - A027656 n

end

end A008808.P5241830612159983547

namespace A008808

/-- `A005843(A008721(n))-A027656(n)` -/
def P5241830612159983547.Spec : Prop :=
  ∀ n, P5241830612159983547.a n = A008808 n

end A008808

/-!
# A008809: Expansion of (1+x^9)/((1-x^2)^2*(1-x^9)).

The programs for A008809, the canonical program `A008809.P1707383882300904773` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008809 has offset 0).

The definition of A008809 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^9)/(1-2x^2+x^4-x^9+2x^11-x^13))` (program `A008809.P1707383882300904773`, by `A008809.P1707383882300904773.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008809.P6179060190597063177

`ogf((1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8)/(1-x-x^2+x^3-x^9+x^10+x^11-x^12))`
-/

namespace A008809.P6179060190597063177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, -1, 1, -1, 1, -1, 1] [1, -1, -1, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1] n

end

end A008809.P6179060190597063177

namespace A008809

/-- `ogf((1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8)/(1-x-x^2+x^3-x^9+x^10+x^11-x^12))` -/
def P6179060190597063177.Spec : Prop :=
  ∀ n, P6179060190597063177.a n = A008809 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6179060190597063177.correct : P6179060190597063177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008809, Nat.add_sub_cancel, A008809.P6179060190597063177.a, A008809.P1707383882300904773.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 0, 0, 0, 0, 0, 0, 0, 0, 1] [1, 0, -2, 0, 1, 0, 0, 0, 0, -1, 0, 2, 0, -1] [1] [1, 0, -2, 0, 1, 0, 0, 0, 0, -1, 0, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -1, 1, -1, 1, -1, 1, -1, 1] [1, -1, -1, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1] [1, 1] [1, 0, -2, 0, 1, 0, 0, 0, 0, -1, 0, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008809

/-! ## A008809.P1707383882300904773

`ogf((1+x^9)/(1-2x^2+x^4-x^9+2x^11-x^13))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008809

/-- `ogf((1+x^9)/(1-2x^2+x^4-x^9+2x^11-x^13))` -/
def P1707383882300904773.Spec : Prop :=
  ∀ n, P1707383882300904773.a n = A008809 n

theorem P1707383882300904773.correct : P1707383882300904773.Spec := by
  intro n
  simp only [A008809]

end A008809

/-! ## A008809.P9583628994896887438

`2*A008722(n)-A027656(n)`
-/

namespace A008809.P9583628994896887438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008722 n - A027656 n

end

end A008809.P9583628994896887438

namespace A008809

/-- `2*A008722(n)-A027656(n)` -/
def P9583628994896887438.Spec : Prop :=
  ∀ n, P9583628994896887438.a n = A008809 n

end A008809

/-! ## A008809.P9868524168608356539

`∑[A194513(n+5)-a(n-1)]` with `a(0)=1`
-/

namespace A008809.P9868524168608356539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A194513 (n + 5) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008809.P9868524168608356539

namespace A008809

/-- `∑[A194513(n+5)-a(n-1)]` -/
def P9868524168608356539.Spec : Prop :=
  ∀ n, P9868524168608356539.a n = A008809 n

end A008809

/-! ## A008809.P14781311387436059984

`A027656(n)+A005843(A008722(n)-A027656(n))`
-/

namespace A008809.P14781311387436059984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n + A005843 (A008722 n - A027656 n).toNat

end

end A008809.P14781311387436059984

namespace A008809

/-- `A027656(n)+A005843(A008722(n)-A027656(n))` -/
def P14781311387436059984.Spec : Prop :=
  ∀ n, P14781311387436059984.a n = A008809 n

end A008809

/-! ## A008809.P10804584508185502434

`A005843(A008722(n))-A027656(n)`
-/

namespace A008809.P10804584508185502434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008722 n).toNat - A027656 n

end

end A008809.P10804584508185502434

namespace A008809

/-- `A005843(A008722(n))-A027656(n)` -/
def P10804584508185502434.Spec : Prop :=
  ∀ n, P10804584508185502434.a n = A008809 n

end A008809

/-! ## A008809.P14485853994983082395

`A008611(∑[A008611(n)]+1)-a(n-1)` with `a(0)=1`
-/

namespace A008809.P14485853994983082395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008611 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat - a (n - 1)

end

end A008809.P14485853994983082395

namespace A008809

/-- `A008611(∑[A008611(n)]+1)-a(n-1)` -/
def P14485853994983082395.Spec : Prop :=
  ∀ n, P14485853994983082395.a n = A008809 n

end A008809

/-!
# A008810: a(n) = ceiling(n^2/3).

The programs for A008810, the canonical program `A008810.P16680249432660166697` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008810 has offset 0).

The definition of A008810 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n²/3)` (program `A008810.P16680249432660166697`, by `A008810.P16680249432660166697.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008810.P16680249432660166697

`ceil(n²/3)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008810

/-- `ceil(n²/3)` -/
def P16680249432660166697.Spec : Prop :=
  ∀ n, P16680249432660166697.a n = A008810 n

theorem P16680249432660166697.correct : P16680249432660166697.Spec := by
  intro n
  simp only [A008810]

end A008810

/-! ## A008810.P15119017821326070081

`ogf((x+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A008810.P15119017821326070081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 0, 1] [1, -2, 1, -1, 2, -1] n

end

end A008810.P15119017821326070081

namespace A008810

/-- `ogf((x+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P15119017821326070081.Spec : Prop :=
  ∀ n, P15119017821326070081.a n = A008810 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P15119017821326070081.correct : P15119017821326070081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008810, Nat.add_sub_cancel, A008810.P15119017821326070081.a, A008810.P16680249432660166697.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A008810

/-! ## A008810.P12228436066984010811

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=6`
-/

namespace A008810.P12228436066984010811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 3, 6] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A008810.P12228436066984010811

namespace A008810

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P12228436066984010811.Spec : Prop :=
  ∀ n, P12228436066984010811.a n = A008810 n

end A008810

/-! ## A008810.P17774876483202604931

`n²-2*A000212(n)`
-/

namespace A008810.P17774876483202604931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 2 * A000212 n

end

end A008810.P17774876483202604931

namespace A008810

/-- `n²-2*A000212(n)` -/
def P17774876483202604931.Spec : Prop :=
  ∀ n, P17774876483202604931.a n = A008810 n

end A008810

/-! ## A008810.P11337338574024953672

`floor(or(2, n²)/3)`
-/

namespace A008810.P11337338574024953672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 2 (n ^ 2) : ℚ) / 3⌋

end

end A008810.P11337338574024953672

namespace A008810

/-- `floor(or(2, n²)/3)` -/
def P11337338574024953672.Spec : Prop :=
  ∀ n, P11337338574024953672.a n = A008810 n

end A008810

/-! ## A008810.P494992457117929220

`floor(xor(2, n²)/3)`
-/

namespace A008810.P494992457117929220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 2 (n ^ 2) : ℚ) / 3⌋

end

end A008810.P494992457117929220

namespace A008810

/-- `floor(xor(2, n²)/3)` -/
def P494992457117929220.Spec : Prop :=
  ∀ n, P494992457117929220.a n = A008810 n

end A008810

/-! ## A008810.P8832056614031426963

`floor(sin(1)+n²/3)`
-/

namespace A008810.P8832056614031426963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (1 : ℝ) + ((n ^ 2 : ℚ) / 3 : ℝ)⌋

end

end A008810.P8832056614031426963

namespace A008810

/-- `floor(sin(1)+n²/3)` -/
def P8832056614031426963.Spec : Prop :=
  ∀ n, P8832056614031426963.a n = A008810 n

end A008810

/-! ## A008810.P14910086487242578446

`round((cos(1)+n²)/3)`
-/

namespace A008810.P14910086487242578446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.cos (1 : ℝ) + (n ^ 2 : ℝ)) / 3)

end

end A008810.P14910086487242578446

namespace A008810

/-- `round((cos(1)+n²)/3)` -/
def P14910086487242578446.Spec : Prop :=
  ∀ n, P14910086487242578446.a n = A008810 n

end A008810

/-! ## A008810.P12425365570602250278

`round((sin(1)+n²)/3)`
-/

namespace A008810.P12425365570602250278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.sin (1 : ℝ) + (n ^ 2 : ℝ)) / 3)

end

end A008810.P12425365570602250278

namespace A008810

/-- `round((sin(1)+n²)/3)` -/
def P12425365570602250278.Spec : Prop :=
  ∀ n, P12425365570602250278.a n = A008810 n

end A008810

/-! ## A008810.P12508203307464100204

`floor(n²/3-cos(3))`
-/

namespace A008810.P12508203307464100204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n ^ 2 : ℚ) / 3 : ℝ) - Real.cos (3 : ℝ)⌋

end

end A008810.P12508203307464100204

namespace A008810

/-- `floor(n²/3-cos(3))` -/
def P12508203307464100204.Spec : Prop :=
  ∀ n, P12508203307464100204.a n = A008810 n

end A008810

/-! ## A008810.P1754297883619289870

`floor((n²-tan(2))/3)`
-/

namespace A008810.P1754297883619289870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n ^ 2 : ℝ) - Real.tan (2 : ℝ)) / 3⌋

end

end A008810.P1754297883619289870

namespace A008810

/-- `floor((n²-tan(2))/3)` -/
def P1754297883619289870.Spec : Prop :=
  ∀ n, P1754297883619289870.a n = A008810 n

end A008810

/-! ## A008810.P16066925530601949817

`round(n²/3-cos(2))`
-/

namespace A008810.P16066925530601949817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n ^ 2 : ℚ) / 3 : ℝ) - Real.cos (2 : ℝ))

end

end A008810.P16066925530601949817

namespace A008810

/-- `round(n²/3-cos(2))` -/
def P16066925530601949817.Spec : Prop :=
  ∀ n, P16066925530601949817.a n = A008810 n

end A008810

/-! ## A008810.P16531183249638979727

`floor(atan(1)+n²/3)`
-/

namespace A008810.P16531183249638979727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (1 : ℝ) + ((n ^ 2 : ℚ) / 3 : ℝ)⌋

end

end A008810.P16531183249638979727

namespace A008810

/-- `floor(atan(1)+n²/3)` -/
def P16531183249638979727.Spec : Prop :=
  ∀ n, P16531183249638979727.a n = A008810 n

end A008810

/-! ## A008810.P9730972250395724846

`round((atan(1)+n²)/3)`
-/

namespace A008810.P9730972250395724846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.arctan (1 : ℝ) + (n ^ 2 : ℝ)) / 3)

end

end A008810.P9730972250395724846

namespace A008810

/-- `round((atan(1)+n²)/3)` -/
def P9730972250395724846.Spec : Prop :=
  ∀ n, P9730972250395724846.a n = A008810 n

end A008810

/-! ## A008810.P7829082421739547417

`floor(tanh(1)+n²/3)`
-/

namespace A008810.P7829082421739547417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tanh (1 : ℝ) + ((n ^ 2 : ℚ) / 3 : ℝ)⌋

end

end A008810.P7829082421739547417

namespace A008810

/-- `floor(tanh(1)+n²/3)` -/
def P7829082421739547417.Spec : Prop :=
  ∀ n, P7829082421739547417.a n = A008810 n

end A008810

/-! ## A008810.P4807832900355624046

`round((sinh(1)+n²)/3)`
-/

namespace A008810.P4807832900355624046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.sinh (1 : ℝ) + (n ^ 2 : ℝ)) / 3)

end

end A008810.P4807832900355624046

namespace A008810

/-- `round((sinh(1)+n²)/3)` -/
def P4807832900355624046.Spec : Prop :=
  ∀ n, P4807832900355624046.a n = A008810 n

end A008810

/-! ## A008810.P5915720324932886571

`round((tanh(1)+n²)/3)`
-/

namespace A008810.P5915720324932886571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.tanh (1 : ℝ) + (n ^ 2 : ℝ)) / 3)

end

end A008810.P5915720324932886571

namespace A008810

/-- `round((tanh(1)+n²)/3)` -/
def P5915720324932886571.Spec : Prop :=
  ∀ n, P5915720324932886571.a n = A008810 n

end A008810

/-! ## A008810.P16963050966190293725

`floor(acot(1)+n²/3)`
-/

namespace A008810.P16963050966190293725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (1 : ℝ) + ((n ^ 2 : ℚ) / 3 : ℝ)⌋

end

end A008810.P16963050966190293725

namespace A008810

/-- `floor(acot(1)+n²/3)` -/
def P16963050966190293725.Spec : Prop :=
  ∀ n, P16963050966190293725.a n = A008810 n

end A008810

/-! ## A008810.P10202345754611460953

`round((cot(1)+n²)/3)`
-/

namespace A008810.P10202345754611460953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.cot (1 : ℝ) + (n ^ 2 : ℝ)) / 3)

end

end A008810.P10202345754611460953

namespace A008810

/-- `round((cot(1)+n²)/3)` -/
def P10202345754611460953.Spec : Prop :=
  ∀ n, P10202345754611460953.a n = A008810 n

end A008810

/-! ## A008810.P12533414991741041619

`floor(cot(3/(n²+3)))`
-/

namespace A008810.P12533414991741041619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (3 / (n ^ 2 + 3 : ℚ) : ℝ)⌋

end

end A008810.P12533414991741041619

namespace A008810

/-- `floor(cot(3/(n²+3)))` -/
def P12533414991741041619.Spec : Prop :=
  ∀ n, P12533414991741041619.a n = A008810 n

end A008810

/-!
# A008811: Expansion of x*(1+x^4)/((1-x)^2*(1-x^4)).

The programs for A008811, the canonical program `A008811.P13227867956857118763` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008811 has offset 0).

The definition of A008811 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+x^5)/(1-2x+x^2-x^4+2x^5-x^6))` (program `A008811.P13227867956857118763`, by `A008811.P13227867956857118763.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008811.P13227867956857118763

`ogf((x+x^5)/(1-2x+x^2-x^4+2x^5-x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008811

/-- `ogf((x+x^5)/(1-2x+x^2-x^4+2x^5-x^6))` -/
def P13227867956857118763.Spec : Prop :=
  ∀ n, P13227867956857118763.a n = A008811 n

theorem P13227867956857118763.correct : P13227867956857118763.Spec := by
  intro n
  simp only [A008811]

end A008811

/-! ## A008811.P1972418989897996532

`(2*n-4)*floor(n/4)-4*floor(n/4)²+n`
-/

namespace A008811.P1972418989897996532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 4) * ⌊(n : ℚ) / 4⌋ - 4 * ⌊(n : ℚ) / 4⌋ ^ 2 + (n : ℤ)

end

end A008811.P1972418989897996532

namespace A008811

/-- `(2*n-4)*floor(n/4)-4*floor(n/4)²+n` -/
def P1972418989897996532.Spec : Prop :=
  ∀ n, P1972418989897996532.a n = A008811 n

end A008811

/-! ## A008811.P2693555363718373881

`2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=7`
-/

namespace A008811.P2693555363718373881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 3, 4, 7] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 4) - 2 * a (n - 5) + a (n - 6)

end

end A008811.P2693555363718373881

namespace A008811

/-- `2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6)` -/
def P2693555363718373881.Spec : Prop :=
  ∀ n, P2693555363718373881.a n = A008811 n

/-- Found by the tactic `generating_function`. -/
theorem P2693555363718373881.correct : P2693555363718373881.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008811, Nat.add_sub_cancel, A008811.P2693555363718373881.a, A008811.P13227867956857118763.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008811

/-! ## A008811.P7849497345049102044

`ceil((n%4+n²)/4)`
-/

namespace A008811.P7849497345049102044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n % 4 + n ^ 2 : ℕ) : ℚ) / 4⌉

end

end A008811.P7849497345049102044

namespace A008811

/-- `ceil((n%4+n²)/4)` -/
def P7849497345049102044.Spec : Prop :=
  ∀ n, P7849497345049102044.a n = A008811 n

end A008811

/-! ## A008811.P13169956343484946160

`ceil((and(2, n)+n²)/4)`
-/

namespace A008811.P13169956343484946160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.land 2 n + n ^ 2 : ℚ) / 4⌉

end

end A008811.P13169956343484946160

namespace A008811

/-- `ceil((and(2, n)+n²)/4)` -/
def P13169956343484946160.Spec : Prop :=
  ∀ n, P13169956343484946160.a n = A008811 n

end A008811

/-! ## A008811.P9598045178298392951

`∑[round(∑[n]/or(2, n+1))]`
-/

namespace A008811.P9598045178298392951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / (Nat.lor 2 (n + 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P9598045178298392951

namespace A008811

/-- `∑[round(∑[n]/or(2, n+1))]` -/
def P9598045178298392951.Spec : Prop :=
  ∀ n, P9598045178298392951.a n = A008811 n

end A008811

/-! ## A008811.P15582332962260644296

`1+∑[or(1, floor((n-1)/2))]`
-/

namespace A008811.P15582332962260644296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P15582332962260644296

namespace A008811

/-- `1+∑[or(1, floor((n-1)/2))]` -/
def P15582332962260644296.Spec : Prop :=
  ∀ n, P15582332962260644296.a n = A008811 n

end A008811

/-! ## A008811.P14137490674291247760

`∑[or(1, ceil((n-2)/2))]+1`
-/

namespace A008811.P14137490674291247760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌈((n : ℤ) - 2 : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A008811.P14137490674291247760

namespace A008811

/-- `∑[or(1, ceil((n-2)/2))]+1` -/
def P14137490674291247760.Spec : Prop :=
  ∀ n, P14137490674291247760.a n = A008811 n

end A008811

/-! ## A008811.P12067042103716884642

`ceil(C(n, 2)/2)+ceil(n/4)`
-/

namespace A008811.P12067042103716884642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose n 2 : ℚ) / 2⌉ + ⌈(n : ℚ) / 4⌉

end

end A008811.P12067042103716884642

namespace A008811

/-- `ceil(C(n, 2)/2)+ceil(n/4)` -/
def P12067042103716884642.Spec : Prop :=
  ∀ n, P12067042103716884642.a n = A008811 n

end A008811

/-! ## A008811.P2850479154527076077

`∑[fp[xor(1, n+1)+n+1]]`
-/

namespace A008811.P2850479154527076077
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1) + (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P2850479154527076077

namespace A008811

/-- `∑[fp[xor(1, n+1)+n+1]]` -/
def P2850479154527076077.Spec : Prop :=
  ∀ n, (P2850479154527076077.a n : ℤ) = A008811 n

end A008811

/-! ## A008811.P10070002641368874195

`∑[2+a(n-4)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A008811.P10070002641368874195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 1, 1] fun n f1 =>
  2 + f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P10070002641368874195

namespace A008811

/-- `∑[2+a(n-4)]` -/
def P10070002641368874195.Spec : Prop :=
  ∀ n, (P10070002641368874195.a n : ℤ) = A008811 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10070002641368874195.correct : P10070002641368874195.Spec := by
  sequence_tactic Tactics.keepers_merged [A008811] [A008811.P10070002641368874195.f1, A008811.P10070002641368874195.a, A008811.P13227867956857118763.a] []

end A008811

/-! ## A008811.P443009004012016356

`∑[∑[lcm(2, a(n-4))]]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A008811.P443009004012016356
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 0] fun n f2 =>
  Nat.lcm 2 (f2 (n - 4))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P443009004012016356

namespace A008811

/-- `∑[∑[lcm(2, a(n-4))]]` -/
def P443009004012016356.Spec : Prop :=
  ∀ n, (P443009004012016356.a n : ℤ) = A008811 n

end A008811

/-! ## A008811.P4288870664610043003

`ceil(or(4, (n+1)*(n-1))/4)`
-/

namespace A008811.P4288870664610043003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.lor 4 ((n + 1 : ℤ) * ((n : ℤ) - 1)) : ℚ) / 4⌉

end

end A008811.P4288870664610043003

namespace A008811

/-- `ceil(or(4, (n+1)*(n-1))/4)` -/
def P4288870664610043003.Spec : Prop :=
  ∀ n, P4288870664610043003.a n = A008811 n

end A008811

/-! ## A008811.P894660496641787452

`round(or(4, (n+1)*(n-1))/4)`
-/

namespace A008811.P894660496641787452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Int.lor 4 ((n + 1 : ℤ) * ((n : ℤ) - 1)) : ℚ) / 4)

end

end A008811.P894660496641787452

namespace A008811

/-- `round(or(4, (n+1)*(n-1))/4)` -/
def P894660496641787452.Spec : Prop :=
  ∀ n, P894660496641787452.a n = A008811 n

end A008811

/-! ## A008811.P15102844281399167483

`(∑[or(3, n-1)]-(n-1))/2`
-/

namespace A008811.P15102844281399167483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 ((n : ℤ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - ((n : ℤ) - 1) : ℤ) : ℚ) / 2

end

end A008811.P15102844281399167483

namespace A008811

/-- `(∑[or(3, n-1)]-(n-1))/2` -/
def P15102844281399167483.Spec : Prop :=
  ∀ n, P15102844281399167483.a n = (A008811 n : ℚ)

end A008811

/-! ## A008811.P5384272332953882841

`∑[∑[(and(n, -n)+n)%4]]-n`
-/

namespace A008811.P5384272332953882841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n : ℤ) (-(n : ℤ)) + (n : ℤ)) 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A008811.P5384272332953882841

namespace A008811

/-- `∑[∑[(and(n, -n)+n)%4]]-n` -/
def P5384272332953882841.Spec : Prop :=
  ∀ n, P5384272332953882841.a n = A008811 n

end A008811

/-! ## A008811.P17682753457561282849

`∑[∑[floor(a(n-4))]]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0, a(4)=0, a(5)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A008811.P17682753457561282849
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 0, 0, 2] fun n f2 =>
  f2 (n - 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P17682753457561282849

namespace A008811

/-- `∑[∑[floor(a(n-4))]]` -/
def P17682753457561282849.Spec : Prop :=
  ∀ n, (P17682753457561282849.a n : ℤ) = A008811 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17682753457561282849.correct : P17682753457561282849.Spec := by
  sequence_tactic Tactics.keepers_merged [A008811] [A008811.P17682753457561282849.f2, A008811.P17682753457561282849.f1, A008811.P17682753457561282849.a, A008811.P13227867956857118763.a] []

end A008811

/-! ## A008811.P2796982653867425612

`a(n-2)+n-gcd(4, a(n-2))%4` with `a(0)=0, a(1)=1`
-/

namespace A008811.P2796982653867425612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (n : ℤ) - ((Int.gcd 4 (a (n - 2)) % 4 : ℕ) : ℤ)

end

end A008811.P2796982653867425612

namespace A008811

/-- `a(n-2)+n-gcd(4, a(n-2))%4` -/
def P2796982653867425612.Spec : Prop :=
  ∀ n, P2796982653867425612.a n = A008811 n

end A008811

/-! ## A008811.P2187182212940110620

`∑[fp[A086970(n)]]`
-/

namespace A008811.P2187182212940110620
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086970 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008811.P2187182212940110620

namespace A008811

/-- `∑[fp[A086970(n)]]` -/
def P2187182212940110620.Spec : Prop :=
  ∀ n, (P2187182212940110620.a n : ℤ) = A008811 n

end A008811

/-! ## A008811.P18100497224190900903

`ceil(A104563(n)/2)`
-/

namespace A008811.P18100497224190900903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A104563 n : ℚ) / 2⌉

end

end A008811.P18100497224190900903

namespace A008811

/-- `ceil(A104563(n)/2)` -/
def P18100497224190900903.Spec : Prop :=
  ∀ n, P18100497224190900903.a n = A008811 n

end A008811

/-!
# A008812: Expansion of (1+x^5)/((1-x)^2*(1-x^5)).

The programs for A008812, the canonical program `A008812.P10015824577188194070` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008812 has offset 0).

The definition of A008812 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^5)/(1-2x+x^2-x^5+2x^6-x^7))` (program `A008812.P10015824577188194070`, by `A008812.P10015824577188194070.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008812.P10015824577188194070

`ogf((1+x^5)/(1-2x+x^2-x^5+2x^6-x^7))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008812

/-- `ogf((1+x^5)/(1-2x+x^2-x^5+2x^6-x^7))` -/
def P10015824577188194070.Spec : Prop :=
  ∀ n, P10015824577188194070.a n = A008812 n

theorem P10015824577188194070.correct : P10015824577188194070.Spec := by
  intro n
  simp only [A008812]

end A008812

/-! ## A008812.P9928718176475192701

`(2*n-3)*floor((n+1)/5)-5*floor((n+1)/5)²+n+1`
-/

namespace A008812.P9928718176475192701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 3) * ⌊(n + 1 : ℚ) / 5⌋ - 5 * ⌊(n + 1 : ℚ) / 5⌋ ^ 2 + (n : ℤ) + 1

end

end A008812.P9928718176475192701

namespace A008812

/-- `(2*n-3)*floor((n+1)/5)-5*floor((n+1)/5)²+n+1` -/
def P9928718176475192701.Spec : Prop :=
  ∀ n, P9928718176475192701.a n = A008812 n

end A008812

/-! ## A008812.P7747498079816017011

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=8, a(6)=11`
-/

namespace A008812.P7747498079816017011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 8, 11] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A008812.P7747498079816017011

namespace A008812

/-- `2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` -/
def P7747498079816017011.Spec : Prop :=
  ∀ n, P7747498079816017011.a n = A008812 n

/-- Found by the tactic `generating_function`. -/
theorem P7747498079816017011.correct : P7747498079816017011.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008812, Nat.add_sub_cancel, A008812.P7747498079816017011.a, A008812.P10015824577188194070.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008812

/-! ## A008812.P13605205156596437101

`∑[or(1, floor(2*n/5))]`
-/

namespace A008812.P13605205156596437101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊2 * ((n : ℚ) / 5)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P13605205156596437101

namespace A008812

/-- `∑[or(1, floor(2*n/5))]` -/
def P13605205156596437101.Spec : Prop :=
  ∀ n, P13605205156596437101.a n = A008812 n

end A008812

/-! ## A008812.P17610753721330737771

`∑[xor(1, 2*floor(n/5))]`
-/

namespace A008812.P17610753721330737771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * ⌊(n : ℚ) / 5⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P17610753721330737771

namespace A008812

/-- `∑[xor(1, 2*floor(n/5))]` -/
def P17610753721330737771.Spec : Prop :=
  ∀ n, P17610753721330737771.a n = A008812 n

end A008812

/-! ## A008812.P7666959078796187836

`∑[1+∑[∑{p}[n, val(#², 5)]]]`
-/

namespace A008812.P7666959078796187836
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), SequenceMachineLib.valuation (p ^ 2) 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P7666959078796187836

namespace A008812

/-- `∑[1+∑[∑{p}[n, val(#², 5)]]]` -/
def P7666959078796187836.Spec : Prop :=
  ∀ n, (P7666959078796187836.a n : ℤ) = A008812 n

end A008812

/-! ## A008812.P9404406195031815525

`∑[1+∑[val(∏{p}[n, #²], 5)]]`
-/

namespace A008812.P9404406195031815525
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f3 n), p ^ 2) 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P9404406195031815525

namespace A008812

/-- `∑[1+∑[val(∏{p}[n, #²], 5)]]` -/
def P9404406195031815525.Spec : Prop :=
  ∀ n, (P9404406195031815525.a n : ℤ) = A008812 n

end A008812

/-! ## A008812.P8654972013082398479

`∑[2+a(n-5)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A008812.P8654972013082398479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n f1 =>
  2 + f1 (n - 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P8654972013082398479

namespace A008812

/-- `∑[2+a(n-5)]` -/
def P8654972013082398479.Spec : Prop :=
  ∀ n, (P8654972013082398479.a n : ℤ) = A008812 n

end A008812

/-! ## A008812.P2296577777157502265

`∑[∑[floor(a(n-5))]]` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A008812.P2296577777157502265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 0, 0, 2] fun n f2 =>
  f2 (n - 5)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P2296577777157502265

namespace A008812

/-- `∑[∑[floor(a(n-5))]]` -/
def P2296577777157502265.Spec : Prop :=
  ∀ n, (P2296577777157502265.a n : ℤ) = A008812 n

end A008812

/-! ## A008812.P16822387418309592923

`∑[-or(1, -ceil((2*n+1)/5))]`
-/

namespace A008812.P16822387418309592923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-⌈(2 * n + 1 : ℚ) / 5⌉)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P16822387418309592923

namespace A008812

/-- `∑[-or(1, -ceil((2*n+1)/5))]` -/
def P16822387418309592923.Spec : Prop :=
  ∀ n, P16822387418309592923.a n = A008812 n

end A008812

/-! ## A008812.P5655082566271083502

`∑[A130497(n)]`
-/

namespace A008812.P5655082566271083502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130497 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P5655082566271083502

namespace A008812

/-- `∑[A130497(n)]` -/
def P5655082566271083502.Spec : Prop :=
  ∀ n, P5655082566271083502.a n = A008812 n

end A008812

/-! ## A008812.P14211379609345040735

`∑[A130496(n)+1]`
-/

namespace A008812.P14211379609345040735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130496 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P14211379609345040735

namespace A008812

/-- `∑[A130496(n)+1]` -/
def P14211379609345040735.Spec : Prop :=
  ∀ n, P14211379609345040735.a n = A008812 n

end A008812

/-! ## A008812.P16528842540673781778

`∑[fp[A168284(n+1)]]`
-/

namespace A008812.P16528842540673781778
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168284 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P16528842540673781778

namespace A008812

/-- `∑[fp[A168284(n+1)]]` -/
def P16528842540673781778.Spec : Prop :=
  ∀ n, (P16528842540673781778.a n : ℤ) = A008812 n

end A008812

/-! ## A008812.P16599479031654320433

`∑[A047369(n+1)-n]`
-/

namespace A008812.P16599479031654320433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047369 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P16599479031654320433

namespace A008812

/-- `∑[A047369(n+1)-n]` -/
def P16599479031654320433.Spec : Prop :=
  ∀ n, P16599479031654320433.a n = A008812 n

end A008812

/-! ## A008812.P17020981775682913181

`∑[A047305(n+1)-(n+1)]`
-/

namespace A008812.P17020981775682913181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047305 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P17020981775682913181

namespace A008812

/-- `∑[A047305(n+1)-(n+1)]` -/
def P17020981775682913181.Spec : Prop :=
  ∀ n, P17020981775682913181.a n = A008812 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17020981775682913181.correct : P17020981775682913181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008812, Nat.add_sub_cancel, A008812.P17020981775682913181.f1, A008812.P17020981775682913181.a, A008812.P10015824577188194070.a, A047305, A047305.P12762120673703858608.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 0, 0, 1] [1, -2, 1, 0, 0, -1, 2, -1] [1] [1, -2, 1, 0, 0, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] [1] [1, -1, 0, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008812

/-! ## A008812.P1677092137679145195

`A008807(2*n)`
-/

namespace A008812.P1677092137679145195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008807 (2 * n)

end

end A008812.P1677092137679145195

namespace A008812

/-- `A008807(2*n)` -/
def P1677092137679145195.Spec : Prop :=
  ∀ n, P1677092137679145195.a n = A008812 n

end A008812

/-! ## A008812.P4428583864868006598

`A008817(Δ[n²])/2`
-/

namespace A008812.P4428583864868006598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008817 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A008812.P4428583864868006598

namespace A008812

/-- `A008817(Δ[n²])/2` -/
def P4428583864868006598.Spec : Prop :=
  ∀ n, P4428583864868006598.a n = (A008812 n : ℚ)

end A008812

/-! ## A008812.P13681143326725001374

`∑[A194509(2*n+1)]`
-/

namespace A008812.P13681143326725001374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194509 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008812.P13681143326725001374

namespace A008812

/-- `∑[A194509(2*n+1)]` -/
def P13681143326725001374.Spec : Prop :=
  ∀ n, P13681143326725001374.a n = A008812 n

end A008812

/-! ## A008812.P6073079617406366459

`A286717(A008810(n+1))`
-/

namespace A008812.P6073079617406366459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286717 (A008810 (n + 1)).toNat

end

end A008812.P6073079617406366459

namespace A008812

/-- `A286717(A008810(n+1))` -/
def P6073079617406366459.Spec : Prop :=
  ∀ n, P6073079617406366459.a n = A008812 n

end A008812

/-! ## A008812.P14739821977078659094

`A058207((n+1)²)`
-/

namespace A008812.P14739821977078659094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058207 ((n + 1) ^ 2)

end

end A008812.P14739821977078659094

namespace A008812

/-- `A058207((n+1)²)` -/
def P14739821977078659094.Spec : Prop :=
  ∀ n, P14739821977078659094.a n = A008812 n

end A008812

/-!
# A008813: Expansion of (1+x^6)/((1-x)^2*(1-x^6)).

The programs for A008813, the canonical program `A008813.P10744003542731930036` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008813 has offset 0).

The definition of A008813 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^6)/(1-2x+x^2-x^6+2x^7-x^8))` (program `A008813.P10744003542731930036`, by `A008813.P10744003542731930036.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008813.P10744003542731930036

`ogf((1+x^6)/(1-2x+x^2-x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008813

/-- `ogf((1+x^6)/(1-2x+x^2-x^6+2x^7-x^8))` -/
def P10744003542731930036.Spec : Prop :=
  ∀ n, P10744003542731930036.a n = A008813 n

theorem P10744003542731930036.correct : P10744003542731930036.Spec := by
  intro n
  simp only [A008813]

end A008813

/-! ## A008813.P5749597345762440494

`(2*n-4)*floor((n+1)/6)-6*floor((n+1)/6)²+n+1`
-/

namespace A008813.P5749597345762440494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 4) * ⌊(n + 1 : ℚ) / 6⌋ - 6 * ⌊(n + 1 : ℚ) / 6⌋ ^ 2 + (n : ℤ) + 1

end

end A008813.P5749597345762440494

namespace A008813

/-- `(2*n-4)*floor((n+1)/6)-6*floor((n+1)/6)²+n+1` -/
def P5749597345762440494.Spec : Prop :=
  ∀ n, P5749597345762440494.a n = A008813 n

end A008813

/-! ## A008813.P16639519802561725245

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=9, a(7)=12`
-/

namespace A008813.P16639519802561725245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 6, 9, 12] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + a (n - 8)

end

end A008813.P16639519802561725245

namespace A008813

/-- `2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` -/
def P16639519802561725245.Spec : Prop :=
  ∀ n, P16639519802561725245.a n = A008813 n

/-- Found by the tactic `generating_function`. -/
theorem P16639519802561725245.correct : P16639519802561725245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008813, Nat.add_sub_cancel, A008813.P16639519802561725245.a, A008813.P10744003542731930036.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008813

/-! ## A008813.P5431184833945744796

`∑[or(1, floor(n/3))]`
-/

namespace A008813.P5431184833945744796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P5431184833945744796

namespace A008813

/-- `∑[or(1, floor(n/3))]` -/
def P5431184833945744796.Spec : Prop :=
  ∀ n, P5431184833945744796.a n = A008813 n

end A008813

/-! ## A008813.P14127081852684883069

`∑[fp[3*fp[or(1, n)]]]`
-/

namespace A008813.P14127081852684883069
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P14127081852684883069

namespace A008813

/-- `∑[fp[3*fp[or(1, n)]]]` -/
def P14127081852684883069.Spec : Prop :=
  ∀ n, (P14127081852684883069.a n : ℤ) = A008813 n

end A008813

/-! ## A008813.P7784539073633038905

`∑[fp[3*fp[xor(1, n)]]]`
-/

namespace A008813.P7784539073633038905
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P7784539073633038905

namespace A008813

/-- `∑[fp[3*fp[xor(1, n)]]]` -/
def P7784539073633038905.Spec : Prop :=
  ∀ n, (P7784539073633038905.a n : ℤ) = A008813 n

end A008813

/-! ## A008813.P4014672749237147928

`∑[comp[or(6, n)]+1-n]`
-/

namespace A008813.P4014672749237147928
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 6 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P4014672749237147928

namespace A008813

/-- `∑[comp[or(6, n)]+1-n]` -/
def P4014672749237147928.Spec : Prop :=
  ∀ n, P4014672749237147928.a n = A008813 n

end A008813

/-! ## A008813.P9494569654455320810

`∑[and(floor(n/3), -2)+1]`
-/

namespace A008813.P9494569654455320810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℚ) / 3⌋ (-2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P9494569654455320810

namespace A008813

/-- `∑[and(floor(n/3), -2)+1]` -/
def P9494569654455320810.Spec : Prop :=
  ∀ n, P9494569654455320810.a n = A008813 n

end A008813

/-! ## A008813.P4172346682241632291

`or(1, floor(n/3))+a(n-1)` with `a(0)=1`
-/

namespace A008813.P4172346682241632291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 ⌊(n : ℚ) / 3⌋ + a (n - 1)

end

end A008813.P4172346682241632291

namespace A008813

/-- `or(1, floor(n/3))+a(n-1)` -/
def P4172346682241632291.Spec : Prop :=
  ∀ n, P4172346682241632291.a n = A008813 n

end A008813

/-! ## A008813.P2798102589685460567

`∑[2+a(n-6)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1`
-/

namespace A008813.P2798102589685460567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1] fun n f1 =>
  2 + f1 (n - 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P2798102589685460567

namespace A008813

/-- `∑[2+a(n-6)]` -/
def P2798102589685460567.Spec : Prop :=
  ∀ n, (P2798102589685460567.a n : ℤ) = A008813 n

end A008813

/-! ## A008813.P3987562432184408882

`∑[floor((n+3)%6/3)+floor(n/3)]`
-/

namespace A008813.P3987562432184408882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n + 3) % 6 : ℕ) : ℚ) / 3⌋ + ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P3987562432184408882

namespace A008813

/-- `∑[floor((n+3)%6/3)+floor(n/3)]` -/
def P3987562432184408882.Spec : Prop :=
  ∀ n, P3987562432184408882.a n = A008813 n

end A008813

/-! ## A008813.P5785083384069011230

`∑[fp[A168328(n+1)]]`
-/

namespace A008813.P5785083384069011230
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168328 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P5785083384069011230

namespace A008813

/-- `∑[fp[A168328(n+1)]]` -/
def P5785083384069011230.Spec : Prop :=
  ∀ n, (P5785083384069011230.a n : ℤ) = A008813 n

end A008813

/-! ## A008813.P8269459353647401525

`∑[A047422(n+1)-n]`
-/

namespace A008813.P8269459353647401525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047422 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P8269459353647401525

namespace A008813

/-- `∑[A047422(n+1)-n]` -/
def P8269459353647401525.Spec : Prop :=
  ∀ n, P8269459353647401525.a n = A008813 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8269459353647401525.correct : P8269459353647401525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008813, Nat.add_sub_cancel, A008813.P8269459353647401525.f1, A008813.P8269459353647401525.a, A008813.P10744003542731930036.a, A047422, A047422.P7884210832905524305.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 0, 0, 0, 1] [1, -2, 1, 0, 0, 0, -1, 2, -1] [1] [1, -2, 1, 0, 0, 0, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008813

/-! ## A008813.P2743570747211729328

`∑[A047593(n+1)-(n+1)]`
-/

namespace A008813.P2743570747211729328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047593 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P2743570747211729328

namespace A008813

/-- `∑[A047593(n+1)-(n+1)]` -/
def P2743570747211729328.Spec : Prop :=
  ∀ n, P2743570747211729328.a n = A008813 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2743570747211729328.correct : P2743570747211729328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008813, Nat.add_sub_cancel, A008813.P2743570747211729328.f1, A008813.P2743570747211729328.a, A008813.P10744003542731930036.a, A047593, A047593.P15181872912811568390.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 0, 0, 0, 1] [1, -2, 1, 0, 0, 0, -1, 2, -1] [1] [1, -2, 1, 0, 0, 0, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008813

/-! ## A008813.P7654245444411163175

`ceil(A267489(n+1)/2)`
-/

namespace A008813.P7654245444411163175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A267489 (n + 1) : ℚ) / 2⌉

end

end A008813.P7654245444411163175

namespace A008813

/-- `ceil(A267489(n+1)/2)` -/
def P7654245444411163175.Spec : Prop :=
  ∀ n, P7654245444411163175.a n = A008813 n

end A008813

/-! ## A008813.P16687809421053324309

`∑[n+1-A341311(n+1)]`
-/

namespace A008813.P16687809421053324309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A341311 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008813.P16687809421053324309

namespace A008813

/-- `∑[n+1-A341311(n+1)]` -/
def P16687809421053324309.Spec : Prop :=
  ∀ n, P16687809421053324309.a n = A008813 n

end A008813

/-! ## A008813.P11973956827451148610

`record[A008820(n)]`
-/

namespace A008813.P11973956827451148610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008820 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008813.P11973956827451148610

namespace A008813

/-- `record[A008820(n)]` -/
def P11973956827451148610.Spec : Prop :=
  ∀ n, P11973956827451148610.a n = A008813 n

end A008813

/-! ## A008813.P1697303019375320091

`A008820(2*n)`
-/

namespace A008813.P1697303019375320091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008820 (2 * n)

end

end A008813.P1697303019375320091

namespace A008813

/-- `A008820(2*n)` -/
def P1697303019375320091.Spec : Prop :=
  ∀ n, P1697303019375320091.a n = A008813 n

end A008813

/-! ## A008813.P12683690523275488200

`A083219(A008810(n+1))`
-/

namespace A008813.P12683690523275488200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083219 (A008810 (n + 1)).toNat

end

end A008813.P12683690523275488200

namespace A008813

/-- `A083219(A008810(n+1))` -/
def P12683690523275488200.Spec : Prop :=
  ∀ n, P12683690523275488200.a n = A008813 n

end A008813

/-! ## A008813.P7742784849778278766

`A004525(A267489(n+1))`
-/

namespace A008813.P7742784849778278766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A267489 (n + 1)).toNat

end

end A008813.P7742784849778278766

namespace A008813

/-- `A004525(A267489(n+1))` -/
def P7742784849778278766.Spec : Prop :=
  ∀ n, P7742784849778278766.a n = A008813 n

end A008813

/-!
# A008814: Expansion of (1+x^7)/((1-x)^2*(1-x^7)).

The programs for A008814, the canonical program `A008814.P12747710307691830017` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008814 has offset 0).

The definition of A008814 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^7)/(1-2x+x^2-x^7+2x^8-x^9))` (program `A008814.P12747710307691830017`, by `A008814.P12747710307691830017.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008814.P12747710307691830017

`ogf((1+x^7)/(1-2x+x^2-x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008814

/-- `ogf((1+x^7)/(1-2x+x^2-x^7+2x^8-x^9))` -/
def P12747710307691830017.Spec : Prop :=
  ∀ n, P12747710307691830017.a n = A008814 n

theorem P12747710307691830017.correct : P12747710307691830017.Spec := by
  intro n
  simp only [A008814]

end A008814

/-! ## A008814.P10752530937674413086

`(2*n-5)*floor((n+1)/7)-7*floor((n+1)/7)²+n+1`
-/

namespace A008814.P10752530937674413086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 5) * ⌊(n + 1 : ℚ) / 7⌋ - 7 * ⌊(n + 1 : ℚ) / 7⌋ ^ 2 + (n : ℤ) + 1

end

end A008814.P10752530937674413086

namespace A008814

/-- `(2*n-5)*floor((n+1)/7)-7*floor((n+1)/7)²+n+1` -/
def P10752530937674413086.Spec : Prop :=
  ∀ n, P10752530937674413086.a n = A008814 n

end A008814

/-! ## A008814.P15103916444763634535

`2*a(n-1)-a(n-2)+a(n-7)-2*a(n-8)+a(n-9)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=10, a(8)=13`
-/

namespace A008814.P15103916444763634535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 6, 7, 10, 13] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 7) - 2 * a (n - 8) + a (n - 9)

end

end A008814.P15103916444763634535

namespace A008814

/-- `2*a(n-1)-a(n-2)+a(n-7)-2*a(n-8)+a(n-9)` -/
def P15103916444763634535.Spec : Prop :=
  ∀ n, P15103916444763634535.a n = A008814 n

/-- Found by the tactic `generating_function`. -/
theorem P15103916444763634535.correct : P15103916444763634535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008814, Nat.add_sub_cancel, A008814.P15103916444763634535.a, A008814.P12747710307691830017.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008814

/-! ## A008814.P17215590828731295569

`∑[a(n-7)+2]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=1`
-/

namespace A008814.P17215590828731295569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 1] fun n f1 =>
  f1 (n - 7) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P17215590828731295569

namespace A008814

/-- `∑[a(n-7)+2]` -/
def P17215590828731295569.Spec : Prop :=
  ∀ n, (P17215590828731295569.a n : ℤ) = A008814 n

end A008814

/-! ## A008814.P14349895818946029052

`∑[or(1, A057356(n))]`
-/

namespace A008814.P14349895818946029052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A057356 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P14349895818946029052

namespace A008814

/-- `∑[or(1, A057356(n))]` -/
def P14349895818946029052.Spec : Prop :=
  ∀ n, P14349895818946029052.a n = A008814 n

end A008814

/-! ## A008814.P1653198101211200615

`∑[∑[A008359(n)%7]]`
-/

namespace A008814.P1653198101211200615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008359 n) 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P1653198101211200615

namespace A008814

/-- `∑[∑[A008359(n)%7]]` -/
def P1653198101211200615.Spec : Prop :=
  ∀ n, P1653198101211200615.a n = A008814 n

end A008814

/-! ## A008814.P17155890397850791134

`∑[fp[A168374(n+1)]]`
-/

namespace A008814.P17155890397850791134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168374 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P17155890397850791134

namespace A008814

/-- `∑[fp[A168374(n+1)]]` -/
def P17155890397850791134.Spec : Prop :=
  ∀ n, (P17155890397850791134.a n : ℤ) = A008814 n

end A008814

/-! ## A008814.P12182006519377357545

`∑[A004273(floor(n/7)+1)]`
-/

namespace A008814.P12182006519377357545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (⌊(n : ℚ) / 7⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P12182006519377357545

namespace A008814

/-- `∑[A004273(floor(n/7)+1)]` -/
def P12182006519377357545.Spec : Prop :=
  ∀ n, P12182006519377357545.a n = A008814 n

end A008814

/-! ## A008814.P5224504517830575062

`∑[A317439(floor(n/7)+1)]`
-/

namespace A008814.P5224504517830575062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (⌊(n : ℚ) / 7⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P5224504517830575062

namespace A008814

/-- `∑[A317439(floor(n/7)+1)]` -/
def P5224504517830575062.Spec : Prop :=
  ∀ n, P5224504517830575062.a n = A008814 n

end A008814

/-! ## A008814.P2866838773711164393

`∑[A109613(A057356(n))]`
-/

namespace A008814.P2866838773711164393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A057356 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P2866838773711164393

namespace A008814

/-- `∑[A109613(A057356(n))]` -/
def P2866838773711164393.Spec : Prop :=
  ∀ n, P2866838773711164393.a n = A008814 n

end A008814

/-! ## A008814.P4526587148278052761

`A008808(2*n)`
-/

namespace A008814.P4526587148278052761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008808 (2 * n)

end

end A008814.P4526587148278052761

namespace A008814

/-- `A008808(2*n)` -/
def P4526587148278052761.Spec : Prop :=
  ∀ n, P4526587148278052761.a n = A008814 n

end A008814

/-! ## A008814.P10396897023100993508

`∑[A144396(A008617(2*n))-2]`
-/

namespace A008814.P10396897023100993508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (A008617 (2 * n)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008814.P10396897023100993508

namespace A008814

/-- `∑[A144396(A008617(2*n))-2]` -/
def P10396897023100993508.Spec : Prop :=
  ∀ n, P10396897023100993508.a n = A008814 n

end A008814

/-!
# A008815: Expansion of (1+x^8)/((1-x)^2*(1-x^8)).

The programs for A008815, the canonical program `A008815.P7779934489680462857` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008815 has offset 0).

The definition of A008815 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^8)/(1-2x+x^2-x^8+2x^9-x^10))` (program `A008815.P7779934489680462857`, by `A008815.P7779934489680462857.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008815.P7779934489680462857

`ogf((1+x^8)/(1-2x+x^2-x^8+2x^9-x^10))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008815

/-- `ogf((1+x^8)/(1-2x+x^2-x^8+2x^9-x^10))` -/
def P7779934489680462857.Spec : Prop :=
  ∀ n, P7779934489680462857.a n = A008815 n

theorem P7779934489680462857.correct : P7779934489680462857.Spec := by
  intro n
  simp only [A008815]

end A008815

/-! ## A008815.P2238216414738206400

`(2*n-6)*floor((n+1)/8)-8*floor((n+1)/8)²+n+1`
-/

namespace A008815.P2238216414738206400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 6) * ⌊(n + 1 : ℚ) / 8⌋ - 8 * ⌊(n + 1 : ℚ) / 8⌋ ^ 2 + (n : ℤ) + 1

end

end A008815.P2238216414738206400

namespace A008815

/-- `(2*n-6)*floor((n+1)/8)-8*floor((n+1)/8)²+n+1` -/
def P2238216414738206400.Spec : Prop :=
  ∀ n, P2238216414738206400.a n = A008815 n

end A008815

/-! ## A008815.P2616539527972735204

`floor((n*(n+2)+14+4*(n%4-1)*(-1)^floor(n/4))/8)`
-/

namespace A008815.P2616539527972735204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n * (n + 2) + 14 : ℚ) + (4 * (((n % 4 : ℕ) : ℤ) - 1) : ℚ) * (-1 : ℚ) ^ (⌊(n : ℚ) / 4⌋ : ℤ)) / 8⌋

end

end A008815.P2616539527972735204

namespace A008815

/-- `floor((n*(n+2)+14+4*(n%4-1)*(-1)^floor(n/4))/8)` -/
def P2616539527972735204.Spec : Prop :=
  ∀ n, P2616539527972735204.a n = A008815 n

end A008815

/-! ## A008815.P11799508729780213648

`2*a(n-1)-a(n-2)+a(n-8)-2*a(n-9)+a(n-10)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=8, a(8)=11, a(9)=14`
-/

namespace A008815.P11799508729780213648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 6, 7, 8, 11, 14] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 8) - 2 * a (n - 9) + a (n - 10)

end

end A008815.P11799508729780213648

namespace A008815

/-- `2*a(n-1)-a(n-2)+a(n-8)-2*a(n-9)+a(n-10)` -/
def P11799508729780213648.Spec : Prop :=
  ∀ n, P11799508729780213648.a n = A008815 n

/-- Found by the tactic `generating_function`. -/
theorem P11799508729780213648.correct : P11799508729780213648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008815, Nat.add_sub_cancel, A008815.P11799508729780213648.a, A008815.P7779934489680462857.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008815

/-! ## A008815.P12863265521915257447

`∑[or(1, floor(n/4))]`
-/

namespace A008815.P12863265521915257447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(n : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P12863265521915257447

namespace A008815

/-- `∑[or(1, floor(n/4))]` -/
def P12863265521915257447.Spec : Prop :=
  ∀ n, P12863265521915257447.a n = A008815 n

end A008815

/-! ## A008815.P11637635523414894916

`∑[floor(record[xor(8, n)]/8)]`
-/

namespace A008815.P11637635523414894916
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 8 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℚ) / 8⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P11637635523414894916

namespace A008815

/-- `∑[floor(record[xor(8, n)]/8)]` -/
def P11637635523414894916.Spec : Prop :=
  ∀ n, P11637635523414894916.a n = A008815 n

end A008815

/-! ## A008815.P12168077239285102948

`∑[xor(1, 2*floor(n/8))]`
-/

namespace A008815.P12168077239285102948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * ⌊(n : ℚ) / 8⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P12168077239285102948

namespace A008815

/-- `∑[xor(1, 2*floor(n/8))]` -/
def P12168077239285102948.Spec : Prop :=
  ∀ n, P12168077239285102948.a n = A008815 n

end A008815

/-! ## A008815.P17402091665570988917

`∑[and(record[xor(8, n)], -8)]/8`
-/

namespace A008815.P17402091665570988917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 8 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) (-8)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 8

end

end A008815.P17402091665570988917

namespace A008815

/-- `∑[and(record[xor(8, n)], -8)]/8` -/
def P17402091665570988917.Spec : Prop :=
  ∀ n, P17402091665570988917.a n = (A008815 n : ℚ)

end A008815

/-! ## A008815.P12154477601616672382

`1+n+∑[and(floor(n/4), -2)]`
-/

namespace A008815.P12154477601616672382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℚ) / 4⌋ (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P12154477601616672382

namespace A008815

/-- `1+n+∑[and(floor(n/4), -2)]` -/
def P12154477601616672382.Spec : Prop :=
  ∀ n, P12154477601616672382.a n = A008815 n

end A008815

/-! ## A008815.P11905722011186461343

`or(floor(n/4), 1)+a(n-1)` with `a(0)=1`
-/

namespace A008815.P11905722011186461343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor ⌊(n : ℚ) / 4⌋ 1 + a (n - 1)

end

end A008815.P11905722011186461343

namespace A008815

/-- `or(floor(n/4), 1)+a(n-1)` -/
def P11905722011186461343.Spec : Prop :=
  ∀ n, P11905722011186461343.a n = A008815 n

end A008815

/-! ## A008815.P11450656518660508574

`∑[fp[A134314(n)]]`
-/

namespace A008815.P11450656518660508574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134314 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P11450656518660508574

namespace A008815

/-- `∑[fp[A134314(n)]]` -/
def P11450656518660508574.Spec : Prop :=
  ∀ n, (P11450656518660508574.a n : ℤ) = A008815 n

end A008815

/-! ## A008815.P7516630240083583089

`∑[fp[A168397(n+1)]]`
-/

namespace A008815.P7516630240083583089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168397 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P7516630240083583089

namespace A008815

/-- `∑[fp[A168397(n+1)]]` -/
def P7516630240083583089.Spec : Prop :=
  ∀ n, (P7516630240083583089.a n : ℤ) = A008815 n

end A008815

/-! ## A008815.P11337357920332117991

`∑[fp[A158496(2*n+1)]]`
-/

namespace A008815.P11337357920332117991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158496 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P11337357920332117991

namespace A008815

/-- `∑[fp[A158496(2*n+1)]]` -/
def P11337357920332117991.Spec : Prop :=
  ∀ n, (P11337357920332117991.a n : ℤ) = A008815 n

end A008815

/-! ## A008815.P14574214158347856153

`∑[A129756(A129756(n))]`
-/

namespace A008815.P14574214158347856153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129756 (A129756 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008815.P14574214158347856153

namespace A008815

/-- `∑[A129756(A129756(n))]` -/
def P14574214158347856153.Spec : Prop :=
  ∀ n, P14574214158347856153.a n = A008815 n

end A008815

/-! ## A008815.P11750611582675962940

`record[A008821(n)]`
-/

namespace A008815.P11750611582675962940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008821 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008815.P11750611582675962940

namespace A008815

/-- `record[A008821(n)]` -/
def P11750611582675962940.Spec : Prop :=
  ∀ n, P11750611582675962940.a n = A008815 n

end A008815

/-! ## A008815.P18085339789607817498

`A008821(2*n)`
-/

namespace A008815.P18085339789607817498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008821 (2 * n)

end

end A008815.P18085339789607817498

namespace A008815

/-- `A008821(2*n)` -/
def P18085339789607817498.Spec : Prop :=
  ∀ n, P18085339789607817498.a n = A008815 n

end A008815

/-!
# A008816: Expansion of (1+x^9)/((1-x)^2*(1-x^9)).

The programs for A008816, the canonical program `A008816.P6736834743893444287` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008816 has offset 0).

The definition of A008816 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^9)/(1-2x+x^2-x^9+2x^10-x^11))` (program `A008816.P6736834743893444287`, by `A008816.P6736834743893444287.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008816.P6736834743893444287

`ogf((1+x^9)/(1-2x+x^2-x^9+2x^10-x^11))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008816

/-- `ogf((1+x^9)/(1-2x+x^2-x^9+2x^10-x^11))` -/
def P6736834743893444287.Spec : Prop :=
  ∀ n, P6736834743893444287.a n = A008816 n

theorem P6736834743893444287.correct : P6736834743893444287.Spec := by
  intro n
  simp only [A008816]

end A008816

/-! ## A008816.P12002602528382333998

`(2*n-7)*floor((n+1)/9)-9*floor((n+1)/9)²+n+1`
-/

namespace A008816.P12002602528382333998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 7) * ⌊(n + 1 : ℚ) / 9⌋ - 9 * ⌊(n + 1 : ℚ) / 9⌋ ^ 2 + (n : ℤ) + 1

end

end A008816.P12002602528382333998

namespace A008816

/-- `(2*n-7)*floor((n+1)/9)-9*floor((n+1)/9)²+n+1` -/
def P12002602528382333998.Spec : Prop :=
  ∀ n, P12002602528382333998.a n = A008816 n

end A008816

/-! ## A008816.P2119920816318190191

`∑[or(1, 2*floor(n/9))]`
-/

namespace A008816.P2119920816318190191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * ⌊(n : ℚ) / 9⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008816.P2119920816318190191

namespace A008816

/-- `∑[or(1, 2*floor(n/9))]` -/
def P2119920816318190191.Spec : Prop :=
  ∀ n, P2119920816318190191.a n = A008816 n

end A008816

/-! ## A008816.P11162123702359756878

`∑[fp[A168419(n+1)]]`
-/

namespace A008816.P11162123702359756878
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168419 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008816.P11162123702359756878

namespace A008816

/-- `∑[fp[A168419(n+1)]]` -/
def P11162123702359756878.Spec : Prop :=
  ∀ n, (P11162123702359756878.a n : ℤ) = A008816 n

end A008816

/-! ## A008816.P5534051256300117337

`floor((∑[A016945(floor(n/9))]+2)/3)`
-/

namespace A008816.P5534051256300117337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 ⌊(n : ℚ) / 9⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℤ) : ℚ) / 3⌋

end

end A008816.P5534051256300117337

namespace A008816

/-- `floor((∑[A016945(floor(n/9))]+2)/3)` -/
def P5534051256300117337.Spec : Prop :=
  ∀ n, P5534051256300117337.a n = A008816 n

end A008816

/-! ## A008816.P7153124238526629406

`A008809(2*n)`
-/

namespace A008816.P7153124238526629406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008809 (2 * n)

end

end A008816.P7153124238526629406

namespace A008816

/-- `A008809(2*n)` -/
def P7153124238526629406.Spec : Prop :=
  ∀ n, P7153124238526629406.a n = A008816 n

end A008816

/-! ## A008816.P6208610066066776115

`∑[A194513(2*n+5)]`
-/

namespace A008816.P6208610066066776115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194513 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008816.P6208610066066776115

namespace A008816

/-- `∑[A194513(2*n+5)]` -/
def P6208610066066776115.Spec : Prop :=
  ∀ n, P6208610066066776115.a n = A008816 n

end A008816

/-!
# A008817: Expansion of (1+x^10)/((1-x)^2*(1-x^10)).

The programs for A008817, the canonical program `A008817.P14091198874485769388` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008817 has offset 0).

The definition of A008817 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^10)/(1-2x+x^2-x^10+2x^11-x^12))` (program `A008817.P14091198874485769388`, by `A008817.P14091198874485769388.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008817.P14945770136080011568

`(2*n-8)*floor((n+1)/10)-10*floor((n+1)/10)²+n+1`
-/

namespace A008817.P14945770136080011568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 8) * ⌊(n + 1 : ℚ) / 10⌋ - 10 * ⌊(n + 1 : ℚ) / 10⌋ ^ 2 + (n : ℤ) + 1

end

end A008817.P14945770136080011568

namespace A008817

/-- `(2*n-8)*floor((n+1)/10)-10*floor((n+1)/10)²+n+1` -/
def P14945770136080011568.Spec : Prop :=
  ∀ n, P14945770136080011568.a n = A008817 n

end A008817

/-! ## A008817.P14091198874485769388

`ogf((1+x^10)/(1-2x+x^2-x^10+2x^11-x^12))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008817

/-- `ogf((1+x^10)/(1-2x+x^2-x^10+2x^11-x^12))` -/
def P14091198874485769388.Spec : Prop :=
  ∀ n, P14091198874485769388.a n = A008817 n

theorem P14091198874485769388.correct : P14091198874485769388.Spec := by
  intro n
  simp only [A008817]

end A008817

/-! ## A008817.P15070473072955282871

`∑[or(1, floor(n/5))]`
-/

namespace A008817.P15070473072955282871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P15070473072955282871

namespace A008817

/-- `∑[or(1, floor(n/5))]` -/
def P15070473072955282871.Spec : Prop :=
  ∀ n, P15070473072955282871.a n = A008817 n

end A008817

/-! ## A008817.P12364281601196231600

`∑[xor(1, 2*floor(n/10))]`
-/

namespace A008817.P12364281601196231600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * ⌊(n : ℚ) / 10⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P12364281601196231600

namespace A008817

/-- `∑[xor(1, 2*floor(n/10))]` -/
def P12364281601196231600.Spec : Prop :=
  ∀ n, P12364281601196231600.a n = A008817 n

end A008817

/-! ## A008817.P6193974449735938714

`∑[floor(n/5)+(floor(n/5)+1)%2]`
-/

namespace A008817.P6193974449735938714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋ + Int.tmod (⌊(n : ℚ) / 5⌋ + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P6193974449735938714

namespace A008817

/-- `∑[floor(n/5)+(floor(n/5)+1)%2]` -/
def P6193974449735938714.Spec : Prop :=
  ∀ n, P6193974449735938714.a n = A008817 n

end A008817

/-! ## A008817.P14553102604235573261

`∑[A005408(floor(n/10))]`
-/

namespace A008817.P14553102604235573261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P14553102604235573261

namespace A008817

/-- `∑[A005408(floor(n/10))]` -/
def P14553102604235573261.Spec : Prop :=
  ∀ n, P14553102604235573261.a n = A008817 n

end A008817

/-! ## A008817.P1528202148089733756

`∑[fp[A168461(n+1)]]`
-/

namespace A008817.P1528202148089733756
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168461 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P1528202148089733756

namespace A008817

/-- `∑[fp[A168461(n+1)]]` -/
def P1528202148089733756.Spec : Prop :=
  ∀ n, (P1528202148089733756.a n : ℤ) = A008817 n

end A008817

/-! ## A008817.P9700972525969436877

`∑[1+2*A059995(n)]`
-/

namespace A008817.P9700972525969436877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A059995 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P9700972525969436877

namespace A008817

/-- `∑[1+2*A059995(n)]` -/
def P9700972525969436877.Spec : Prop :=
  ∀ n, P9700972525969436877.a n = A008817 n

end A008817

/-! ## A008817.P16715723078281399168

`∑[n+1-A081599(n)]`
-/

namespace A008817.P16715723078281399168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A081599 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P16715723078281399168

namespace A008817

/-- `∑[n+1-A081599(n)]` -/
def P16715723078281399168.Spec : Prop :=
  ∀ n, P16715723078281399168.a n = A008817 n

end A008817

/-! ## A008817.P5599138284753518081

`∑[A004273(ceil((n+1)/10))]`
-/

namespace A008817.P5599138284753518081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 ⌈(n + 1 : ℚ) / 10⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P5599138284753518081

namespace A008817

/-- `∑[A004273(ceil((n+1)/10))]` -/
def P5599138284753518081.Spec : Prop :=
  ∀ n, P5599138284753518081.a n = A008817 n

end A008817

/-! ## A008817.P11721291810629814768

`∑[A129756(2*floor(n/5)+1)]`
-/

namespace A008817.P11721291810629814768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129756 (2 * ⌊(n : ℚ) / 5⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P11721291810629814768

namespace A008817

/-- `∑[A129756(2*floor(n/5)+1)]` -/
def P11721291810629814768.Spec : Prop :=
  ∀ n, P11721291810629814768.a n = A008817 n

end A008817

/-! ## A008817.P1473121517840892476

`∑[A109613(A002266(n))]`
-/

namespace A008817.P1473121517840892476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A002266 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P1473121517840892476

namespace A008817

/-- `∑[A109613(A002266(n))]` -/
def P1473121517840892476.Spec : Prop :=
  ∀ n, P1473121517840892476.a n = A008817 n

end A008817

/-! ## A008817.P229235091036702580

`∑[∑[A312333(2*n)%4]]`
-/

namespace A008817.P229235091036702580
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A312333 (2 * n)) 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008817.P229235091036702580

namespace A008817

/-- `∑[∑[A312333(2*n)%4]]` -/
def P229235091036702580.Spec : Prop :=
  ∀ n, P229235091036702580.a n = A008817 n

end A008817

/-!
# A008818: Expansion of (1+2*x^3+x^4)/((1-x^2)^2*(1-x^4)); Molien series for 3-dimensional representation of group 2x = [ 2+,4+ ] = CC_4 = C4.

The programs for A008818, the canonical program `A008818.P17170823525312792612` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008818 has offset 0).

The definition of A008818 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^3+x^4)/(1-2x^2+2x^6-x^8))` (program `A008818.P17170823525312792612`, by `A008818.P17170823525312792612.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008818.P17170823525312792612

`ogf((1+2x^3+x^4)/(1-2x^2+2x^6-x^8))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008818

/-- `ogf((1+2x^3+x^4)/(1-2x^2+2x^6-x^8))` -/
def P17170823525312792612.Spec : Prop :=
  ∀ n, P17170823525312792612.a n = A008818 n

theorem P17170823525312792612.correct : P17170823525312792612.Spec := by
  intro n
  simp only [A008818]

end A008818

/-! ## A008818.P7980659554433478142

`(n/2+9/4)*floor(n/2)+floor((n+1)/4)-(n²+7*n)/8+1`
-/

namespace A008818.P7980659554433478142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2 + (9 : ℚ) / 4) * (⌊(n : ℚ) / 2⌋ : ℚ) + (⌊(n + 1 : ℚ) / 4⌋ : ℚ) - (n ^ 2 + 7 * n : ℚ) / 8 + 1

end

end A008818.P7980659554433478142

namespace A008818

/-- `(n/2+9/4)*floor(n/2)+floor((n+1)/4)-(n²+7*n)/8+1` -/
def P7980659554433478142.Spec : Prop :=
  ∀ n, P7980659554433478142.a n = (A008818 n : ℚ)

end A008818

/-! ## A008818.P16349017681151196634

`floor(∑[n/2-floor(a(n-1))])` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A008818.P16349017681151196634
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℚ) / 2 - (⌊f1 (n - 1)⌋ : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A008818.P16349017681151196634

namespace A008818

/-- `floor(∑[n/2-floor(a(n-1))])` -/
def P16349017681151196634.Spec : Prop :=
  ∀ n, P16349017681151196634.a n = A008818 n

end A008818

/-! ## A008818.P7694364056255851668

`C(floor(n/2)+2, 2)-ceil(n/4)`
-/

namespace A008818.P7694364056255851668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2 : ℤ) - ⌈(n : ℚ) / 4⌉

end

end A008818.P7694364056255851668

namespace A008818

/-- `C(floor(n/2)+2, 2)-ceil(n/4)` -/
def P7694364056255851668.Spec : Prop :=
  ∀ n, P7694364056255851668.a n = A008818 n

end A008818

/-! ## A008818.P954127670039545774

`∑[∑[(-1)^∑[∑[n]]-a(n-1)]]` with `a(0)=1`
-/

namespace A008818.P954127670039545774
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (-1) ^ (∑ j ∈ Finset.range (n + 1), f3 j) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P954127670039545774

namespace A008818

/-- `∑[∑[(-1)^∑[∑[n]]-a(n-1)]]` -/
def P954127670039545774.Spec : Prop :=
  ∀ n, P954127670039545774.a n = A008818 n

end A008818

/-! ## A008818.P5708273454809615930

`∑[∑[2%(2*a(n-1)-n)-(a(n-1)+1)]]` with `a(0)=1`
-/

namespace A008818.P5708273454809615930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  Int.tmod 2 (2 * f2 (n - 1) - (n : ℤ)) - (f2 (n - 1) + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P5708273454809615930

namespace A008818

/-- `∑[∑[2%(2*a(n-1)-n)-(a(n-1)+1)]]` -/
def P5708273454809615930.Spec : Prop :=
  ∀ n, P5708273454809615930.a n = A008818 n

end A008818

/-! ## A008818.P13956728560226521556

`∑[A110514(n)]`
-/

namespace A008818.P13956728560226521556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P13956728560226521556

namespace A008818

/-- `∑[A110514(n)]` -/
def P13956728560226521556.Spec : Prop :=
  ∀ n, P13956728560226521556.a n = A008818 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13956728560226521556.correct : P13956728560226521556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008818, Nat.add_sub_cancel, A008818.P13956728560226521556.f1, A008818.P13956728560226521556.a, A008818.P17170823525312792612.a, A110514, A110514.P12722132875319943695.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 2, 1] [1, 0, -2, 0, 0, 0, 2, 0, -1] [1] [1, 0, -2, 0, 0, 0, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 1, 1] [1, 0, -1, 0, -1, 0, 1] [1, 1] [1, 1, -1, -1, -1, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008818

/-! ## A008818.P4050708150055990699

`A166515(xor(1, n))`
-/

namespace A008818.P4050708150055990699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166515 (Nat.xor 1 n)

end

end A008818.P4050708150055990699

namespace A008818

/-- `A166515(xor(1, n))` -/
def P4050708150055990699.Spec : Prop :=
  ∀ n, P4050708150055990699.a n = A008818 n

end A008818

/-! ## A008818.P12510746829911915641

`∑[∑[A110516(n)]]`
-/

namespace A008818.P12510746829911915641
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110516 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P12510746829911915641

namespace A008818

/-- `∑[∑[A110516(n)]]` -/
def P12510746829911915641.Spec : Prop :=
  ∀ n, P12510746829911915641.a n = A008818 n

end A008818

/-! ## A008818.P1764844940723476296

`A212988(n)-a(n-1)` with `a(0)=1`
-/

namespace A008818.P1764844940723476296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A212988 n - a (n - 1)

end

end A008818.P1764844940723476296

namespace A008818

/-- `A212988(n)-a(n-1)` -/
def P1764844940723476296.Spec : Prop :=
  ∀ n, P1764844940723476296.a n = A008818 n

end A008818

/-! ## A008818.P10979592966556541138

`∑[A106249(n)-a(n-1)]` with `a(0)=1`
-/

namespace A008818.P10979592966556541138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A106249 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P10979592966556541138

namespace A008818

/-- `∑[A106249(n)-a(n-1)]` -/
def P10979592966556541138.Spec : Prop :=
  ∀ n, P10979592966556541138.a n = A008818 n

end A008818

/-! ## A008818.P8802023332758447205

`∑[∑[2-(A000045(gcd(n+3, n-1))+a(n-1))]]` with `a(0)=1`
-/

namespace A008818.P8802023332758447205
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  2 - (A000045 (Int.gcd (n + 3 : ℤ) ((n : ℤ) - 1)) + f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P8802023332758447205

namespace A008818

/-- `∑[∑[2-(A000045(gcd(n+3, n-1))+a(n-1))]]` -/
def P8802023332758447205.Spec : Prop :=
  ∀ n, P8802023332758447205.a n = A008818 n

end A008818

/-! ## A008818.P8950806511197191098

`∑[∑[A181983(A083219(n+1))]]`
-/

namespace A008818.P8950806511197191098
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181983 (A083219 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P8950806511197191098

namespace A008818

/-- `∑[∑[A181983(A083219(n+1))]]` -/
def P8950806511197191098.Spec : Prop :=
  ∀ n, P8950806511197191098.a n = A008818 n

end A008818

/-! ## A008818.P11395351925555325536

`∑[∑[A181983(A187180(n+2))]]`
-/

namespace A008818.P11395351925555325536
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181983 (A187180 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P11395351925555325536

namespace A008818

/-- `∑[∑[A181983(A187180(n+2))]]` -/
def P11395351925555325536.Spec : Prop :=
  ∀ n, P11395351925555325536.a n = A008818 n

end A008818

/-! ## A008818.P12213178594069568507

`∑[A215495(n+1)-A110659(2*n+1)]`
-/

namespace A008818.P12213178594069568507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215495 (n + 1) - A110659 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008818.P12213178594069568507

namespace A008818

/-- `∑[A215495(n+1)-A110659(2*n+1)]` -/
def P12213178594069568507.Spec : Prop :=
  ∀ n, P12213178594069568507.a n = A008818 n

end A008818

/-! ## A008818.P4635746218658707652

`A110654(A110654(n+3)²-(n+3))`
-/

namespace A008818.P4635746218658707652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A110654 (n + 3) ^ 2 - (n + 3 : ℤ)).toNat

end

end A008818.P4635746218658707652

namespace A008818

/-- `A110654(A110654(n+3)²-(n+3))` -/
def P4635746218658707652.Spec : Prop :=
  ∀ n, P4635746218658707652.a n = A008818 n

end A008818

/-!
# A008819: Expansion of (1+2*x^5+x^8)/((1-x^2)^2*(1-x^8)).

The programs for A008819, the canonical program `A008819.P1944870302463676042` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008819 has offset 0).

The definition of A008819 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^5+x^8)/(1-2x^2+x^4-x^8+2x^10-x^12))` (program `A008819.P1944870302463676042`, by `A008819.P1944870302463676042.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008819.P1944870302463676042

`ogf((1+2x^5+x^8)/(1-2x^2+x^4-x^8+2x^10-x^12))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008819

/-- `ogf((1+2x^5+x^8)/(1-2x^2+x^4-x^8+2x^10-x^12))` -/
def P1944870302463676042.Spec : Prop :=
  ∀ n, P1944870302463676042.a n = A008819 n

theorem P1944870302463676042.correct : P1944870302463676042.Spec := by
  intro n
  simp only [A008819]

end A008819

/-! ## A008819.P11084510522512098982

`2*A008734(n)-A027656(n)`
-/

namespace A008819.P11084510522512098982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008734 n - A027656 n

end

end A008819.P11084510522512098982

namespace A008819

/-- `2*A008734(n)-A027656(n)` -/
def P11084510522512098982.Spec : Prop :=
  ∀ n, P11084510522512098982.a n = A008819 n

end A008819

/-! ## A008819.P4902919350633148868

`A008642(n)-A004524(A052938(n))`
-/

namespace A008819.P4902919350633148868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 n - A004524 (A052938 n).toNat

end

end A008819.P4902919350633148868

namespace A008819

/-- `A008642(n)-A004524(A052938(n))` -/
def P4902919350633148868.Spec : Prop :=
  ∀ n, P4902919350633148868.a n = A008819 n

end A008819

/-! ## A008819.P8478427653859642831

`A130519(A028242(n+1))+A008734(n)`
-/

namespace A008819.P8478427653859642831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (A028242 (n + 1)).toNat + A008734 n

end

end A008819.P8478427653859642831

namespace A008819

/-- `A130519(A028242(n+1))+A008734(n)` -/
def P8478427653859642831.Spec : Prop :=
  ∀ n, P8478427653859642831.a n = A008819 n

end A008819

/-! ## A008819.P2603983375495177433

`A182568(A052938(n))+A142150(n+2)`
-/

namespace A008819.P2603983375495177433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182568 (A052938 n).toNat + A142150 (n + 2)

end

end A008819.P2603983375495177433

namespace A008819

/-- `A182568(A052938(n))+A142150(n+2)` -/
def P2603983375495177433.Spec : Prop :=
  ∀ n, P2603983375495177433.a n = A008819 n

end A008819

/-! ## A008819.P7764434600505479423

`A008642(n)-A112689(A007494(n))`
-/

namespace A008819.P7764434600505479423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 n - A112689 (A007494 n).toNat

end

end A008819.P7764434600505479423

namespace A008819

/-- `A008642(n)-A112689(A007494(n))` -/
def P7764434600505479423.Spec : Prop :=
  ∀ n, P7764434600505479423.a n = A008819 n

end A008819

/-! ## A008819.P17836606829854987545

`A027656(n)+A005843(A008734(n)-A027656(n))`
-/

namespace A008819.P17836606829854987545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n + A005843 (A008734 n - A027656 n).toNat

end

end A008819.P17836606829854987545

namespace A008819

/-- `A027656(n)+A005843(A008734(n)-A027656(n))` -/
def P17836606829854987545.Spec : Prop :=
  ∀ n, P17836606829854987545.a n = A008819 n

end A008819

/-! ## A008819.P11403120085669568593

`A005843(A008734(n))-A027656(n)`
-/

namespace A008819.P11403120085669568593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008734 n).toNat - A027656 n

end

end A008819.P11403120085669568593

namespace A008819

/-- `A005843(A008734(n))-A027656(n)` -/
def P11403120085669568593.Spec : Prop :=
  ∀ n, P11403120085669568593.a n = A008819 n

end A008819

/-! ## A008819.P2907893153728641170

`A005843(A008734(n))-A142150(n+2)`
-/

namespace A008819.P2907893153728641170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008734 n).toNat - A142150 (n + 2)

end

end A008819.P2907893153728641170

namespace A008819

/-- `A005843(A008734(n))-A142150(n+2)` -/
def P2907893153728641170.Spec : Prop :=
  ∀ n, P2907893153728641170.a n = A008819 n

end A008819

/-! ## A008819.P2892003653192940644

`A106249(A008818(n)-A087960(n))`
-/

namespace A008819.P2892003653192940644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106249 (A008818 n - A087960 n).toNat

end

end A008819.P2892003653192940644

namespace A008819

/-- `A106249(A008818(n)-A087960(n))` -/
def P2892003653192940644.Spec : Prop :=
  ∀ n, P2892003653192940644.a n = A008819 n

end A008819

/-! ## A008819.P14857536400428398330

`A004524(∑[A026741(n+9)-A004524(n+14)])`
-/

namespace A008819.P14857536400428398330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 9) - A004524 (n + 14)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A008819.P14857536400428398330

namespace A008819

/-- `A004524(∑[A026741(n+9)-A004524(n+14)])` -/
def P14857536400428398330.Spec : Prop :=
  ∀ n, P14857536400428398330.a n = A008819 n

end A008819

/-!
# A008820: Expansion of (1+2*x^7+x^12)/((1-x^2)^2*(1-x^12)).

The programs for A008820, the canonical program `A008820.P15486652155251508926` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008820 has offset 0).

The definition of A008820 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^7+x^12)/(1-2x^2+x^4-x^12+2x^14-x^16))` (program `A008820.P15486652155251508926`, by `A008820.P15486652155251508926.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008820.P15486652155251508926

`ogf((1+2x^7+x^12)/(1-2x^2+x^4-x^12+2x^14-x^16))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008820

/-- `ogf((1+2x^7+x^12)/(1-2x^2+x^4-x^12+2x^14-x^16))` -/
def P15486652155251508926.Spec : Prop :=
  ∀ n, P15486652155251508926.a n = A008820 n

theorem P15486652155251508926.correct : P15486652155251508926.Spec := by
  intro n
  simp only [A008820]

end A008820

/-! ## A008820.P805558653586526579

`2*A008735(n)-A027656(n)`
-/

namespace A008820.P805558653586526579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008735 n - A027656 n

end

end A008820.P805558653586526579

namespace A008820

/-- `2*A008735(n)-A027656(n)` -/
def P805558653586526579.Spec : Prop :=
  ∀ n, P805558653586526579.a n = A008820 n

end A008820

/-! ## A008820.P14123640301137775825

`A008735(n)+A025895(A146951(n))-A027656(n)`
-/

namespace A008820.P14123640301137775825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008735 n + (A025895 (A146951 n).toNat - A027656 n)

end

end A008820.P14123640301137775825

namespace A008820

/-- `A008735(n)+A025895(A146951(n))-A027656(n)` -/
def P14123640301137775825.Spec : Prop :=
  ∀ n, P14123640301137775825.a n = A008820 n

end A008820

/-! ## A008820.P17726248627117179827

`A025895(A187715(n+2))+A008735(n)-A027656(n)`
-/

namespace A008820.P17726248627117179827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025895 (A187715 (n + 2)).toNat + (A008735 n - A027656 n)

end

end A008820.P17726248627117179827

namespace A008820

/-- `A025895(A187715(n+2))+A008735(n)-A027656(n)` -/
def P17726248627117179827.Spec : Prop :=
  ∀ n, P17726248627117179827.a n = A008820 n

end A008820

/-! ## A008820.P11471405740554633704

`A027656(n)+A005843(A008735(n)-A027656(n))`
-/

namespace A008820.P11471405740554633704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n + A005843 (A008735 n - A027656 n).toNat

end

end A008820.P11471405740554633704

namespace A008820

/-- `A027656(n)+A005843(A008735(n)-A027656(n))` -/
def P11471405740554633704.Spec : Prop :=
  ∀ n, P11471405740554633704.a n = A008820 n

end A008820

/-! ## A008820.P15008335137778747154

`A005843(A008735(n))-A027656(n)`
-/

namespace A008820.P15008335137778747154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008735 n).toNat - A027656 n

end

end A008820.P15008335137778747154

namespace A008820

/-- `A005843(A008735(n))-A027656(n)` -/
def P15008335137778747154.Spec : Prop :=
  ∀ n, P15008335137778747154.a n = A008820 n

end A008820

/-!
# A008821: Expansion of (1+2*x^9+x^16)/((1-x^2)^2*(1-x^16)).

The programs for A008821, there is no canonical definition to state claims against.
-/

/-! ## A008821.P12070500604422867906

`2*A008736(n)-A027656(n)`
-/

namespace A008821.P12070500604422867906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008736 n - A027656 n

end

end A008821.P12070500604422867906

/-! ## A008821.P17175725675313016988

`A027656(n)+A005843(A008736(n)-A027656(n))`
-/

namespace A008821.P17175725675313016988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n + A005843 (A008736 n - A027656 n).toNat

end

end A008821.P17175725675313016988

/-! ## A008821.P5056238804079526549

`A005843(A008736(n))-A027656(n)`
-/

namespace A008821.P5056238804079526549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008736 n).toNat - A027656 n

end

end A008821.P5056238804079526549

/-! ## A008821.P13534844271809971200

`A005843(A008736(n))-∑[A001057(n+1)]`
-/

namespace A008821.P13534844271809971200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A008736 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008821.P13534844271809971200

/-! ## A008821.P673100632652716601

`A035156(A329662(n))`
-/

namespace A008821.P673100632652716601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035156 (A329662 n).toNat

end

end A008821.P673100632652716601

/-!
# A008822: Expansion of (1 + 2*x^2 + x^3)/((1 - x)^2*(1 - x^3)).

The programs for A008822, the canonical program `A008822.P10157306821716189224` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008822 has offset 0).

The definition of A008822 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^2+x^3)/(1-2x+x^2-x^3+2x^4-x^5))` (program `A008822.P10157306821716189224`, by `A008822.P10157306821716189224.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008822.P8341966346329364845

`ceil((n+1)*(2*n+1)/3)`
-/

namespace A008822.P8341966346329364845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1) * (2 * n + 1) : ℚ) / 3⌉

end

end A008822.P8341966346329364845

namespace A008822

/-- `ceil((n+1)*(2*n+1)/3)` -/
def P8341966346329364845.Spec : Prop :=
  ∀ n, P8341966346329364845.a n = A008822 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P8341966346329364845.correct : P8341966346329364845.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008822, Nat.add_sub_cancel, A008822.P8341966346329364845.a, A008822.P10157306821716189224.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A008822

/-! ## A008822.P10157306821716189224

`ogf((1+2x^2+x^3)/(1-2x+x^2-x^3+2x^4-x^5))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008822

/-- `ogf((1+2x^2+x^3)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P10157306821716189224.Spec : Prop :=
  ∀ n, P10157306821716189224.a n = A008822 n

theorem P10157306821716189224.correct : P10157306821716189224.Spec := by
  intro n
  simp only [A008822]

end A008822

/-! ## A008822.P2617289678967552876

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=10, a(4)=15`
-/

namespace A008822.P2617289678967552876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5, 10, 15] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A008822.P2617289678967552876

namespace A008822

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P2617289678967552876.Spec : Prop :=
  ∀ n, P2617289678967552876.a n = A008822 n

/-- Found by the tactic `generating_function`. -/
theorem P2617289678967552876.correct : P2617289678967552876.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008822, Nat.add_sub_cancel, A008822.P2617289678967552876.a, A008822.P10157306821716189224.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008822

/-! ## A008822.P5872008169962319919

`∑[or(1, comp[or(3, n)])]`
-/

namespace A008822.P5872008169962319919
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P5872008169962319919

namespace A008822

/-- `∑[or(1, comp[or(3, n)])]` -/
def P5872008169962319919.Spec : Prop :=
  ∀ n, (P5872008169962319919.a n : ℤ) = A008822 n

end A008822

/-! ## A008822.P17106402971850496257

`∑[or(1, floor(4*n/3))]`
-/

namespace A008822.P17106402971850496257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(4 * n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P17106402971850496257

namespace A008822

/-- `∑[or(1, floor(4*n/3))]` -/
def P17106402971850496257.Spec : Prop :=
  ∀ n, P17106402971850496257.a n = A008822 n

end A008822

/-! ## A008822.P435377439032228849

`∑[∑[abs((1-∑[n])%3)]]`
-/

namespace A008822.P435377439032228849
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (1 - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)) 3|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P435377439032228849

namespace A008822

/-- `∑[∑[abs((1-∑[n])%3)]]` -/
def P435377439032228849.Spec : Prop :=
  ∀ n, P435377439032228849.a n = A008822 n

end A008822

/-! ## A008822.P16602724167814962489

`∑[∑[(-1)^(n%3)]+n]`
-/

namespace A008822.P16602724167814962489
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P16602724167814962489

namespace A008822

/-- `∑[∑[(-1)^(n%3)]+n]` -/
def P16602724167814962489.Spec : Prop :=
  ∀ n, P16602724167814962489.a n = A008822 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16602724167814962489.correct : P16602724167814962489.Spec := by
  sequence_tactic Tactics.keepers_merged [A008822] [A008822.P16602724167814962489.f2, A008822.P16602724167814962489.f1, A008822.P16602724167814962489.a, A008822.P10157306821716189224.a] []

end A008822

/-! ## A008822.P8334811319828809460

`∑[a(n-3)+4]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A008822.P8334811319828809460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  f1 (n - 3) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P8334811319828809460

namespace A008822

/-- `∑[a(n-3)+4]` -/
def P8334811319828809460.Spec : Prop :=
  ∀ n, (P8334811319828809460.a n : ℤ) = A008822 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8334811319828809460.correct : P8334811319828809460.Spec := by
  sequence_tactic Tactics.keepers_merged [A008822] [A008822.P8334811319828809460.f1, A008822.P8334811319828809460.a, A008822.P10157306821716189224.a] []

end A008822

/-! ## A008822.P8575822123703847531

`ceil(C(2*(n+1), 2)/3)`
-/

namespace A008822.P8575822123703847531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (2 * (n + 1)) 2 : ℚ) / 3⌉

end

end A008822.P8575822123703847531

namespace A008822

/-- `ceil(C(2*(n+1), 2)/3)` -/
def P8575822123703847531.Spec : Prop :=
  ∀ n, P8575822123703847531.a n = A008822 n

end A008822

/-! ## A008822.P8337183867391250882

`∑[∑[(∑[n]-1)%3]+2]`
-/

namespace A008822.P8337183867391250882
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - 1) 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P8337183867391250882

namespace A008822

/-- `∑[∑[(∑[n]-1)%3]+2]` -/
def P8337183867391250882.Spec : Prop :=
  ∀ n, P8337183867391250882.a n = A008822 n

end A008822

/-! ## A008822.P13355578433473222462

`∑[∑[gcd(3, ∑[n])-1]-1]`
-/

namespace A008822.P13355578433473222462
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 3 (∑ j ∈ Finset.range (n + 1), f3 j) : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P13355578433473222462

namespace A008822

/-- `∑[∑[gcd(3, ∑[n])-1]-1]` -/
def P13355578433473222462.Spec : Prop :=
  ∀ n, P13355578433473222462.a n = A008822 n

end A008822

/-! ## A008822.P16412364913108327145

`∑[∑[abs(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A008822.P16412364913108327145
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P16412364913108327145

namespace A008822

/-- `∑[∑[abs(a(n-3))]]` -/
def P16412364913108327145.Spec : Prop :=
  ∀ n, (P16412364913108327145.a n : ℤ) = A008822 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16412364913108327145.correct : P16412364913108327145.Spec := by
  sequence_tactic Tactics.keepers_merged [A008822] [A008822.P16412364913108327145.f2, A008822.P16412364913108327145.f1, A008822.P16412364913108327145.a, A008822.P10157306821716189224.a] []

end A008822

/-! ## A008822.P10213100261811693627

`∑[∑[lcm(2, a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A008822.P10213100261811693627
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f2 =>
  Nat.lcm 2 (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P10213100261811693627

namespace A008822

/-- `∑[∑[lcm(2, a(n-3))]]` -/
def P10213100261811693627.Spec : Prop :=
  ∀ n, (P10213100261811693627.a n : ℤ) = A008822 n

end A008822

/-! ## A008822.P13045063028812088379

`∑[∑[dr(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A008822.P13045063028812088379
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (n - 3) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P13045063028812088379

namespace A008822

/-- `∑[∑[dr(a(n-3))]]` -/
def P13045063028812088379.Spec : Prop :=
  ∀ n, (P13045063028812088379.a n : ℤ) = A008822 n

end A008822

/-! ## A008822.P2607861759964511585

`∑[∑[floor(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A008822.P2607861759964511585
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P2607861759964511585

namespace A008822

/-- `∑[∑[floor(a(n-3))]]` -/
def P2607861759964511585.Spec : Prop :=
  ∀ n, (P2607861759964511585.a n : ℤ) = A008822 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2607861759964511585.correct : P2607861759964511585.Spec := by
  sequence_tactic Tactics.keepers_merged [A008822] [A008822.P2607861759964511585.f2, A008822.P2607861759964511585.f1, A008822.P2607861759964511585.a, A008822.P10157306821716189224.a] []

end A008822

/-! ## A008822.P9016854274150613375

`∑[∑[ceil(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A008822.P9016854274150613375
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P9016854274150613375

namespace A008822

/-- `∑[∑[ceil(a(n-3))]]` -/
def P9016854274150613375.Spec : Prop :=
  ∀ n, (P9016854274150613375.a n : ℤ) = A008822 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9016854274150613375.correct : P9016854274150613375.Spec := by
  sequence_tactic Tactics.keepers_merged [A008822] [A008822.P9016854274150613375.f2, A008822.P9016854274150613375.f1, A008822.P9016854274150613375.a, A008822.P10157306821716189224.a] []

end A008822

/-! ## A008822.P4250011597149452501

`∑[∑[round(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`

`round` is left out, it is the identity on integers.
-/

namespace A008822.P4250011597149452501
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P4250011597149452501

namespace A008822

/-- `∑[∑[round(a(n-3))]]` -/
def P4250011597149452501.Spec : Prop :=
  ∀ n, (P4250011597149452501.a n : ℤ) = A008822 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4250011597149452501.correct : P4250011597149452501.Spec := by
  sequence_tactic Tactics.keepers_merged [A008822] [A008822.P4250011597149452501.f2, A008822.P4250011597149452501.f1, A008822.P4250011597149452501.a, A008822.P10157306821716189224.a] []

end A008822

/-! ## A008822.P15781935977594748314

`4*n+a(n-3)-3` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A008822.P15781935977594748314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  (4 * n : ℤ) + (a (n - 3) - 3)

end

end A008822.P15781935977594748314

namespace A008822

/-- `4*n+a(n-3)-3` -/
def P15781935977594748314.Spec : Prop :=
  ∀ n, P15781935977594748314.a n = A008822 n

/-- Found by the tactic `generating_function`. -/
theorem P15781935977594748314.correct : P15781935977594748314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008822, Nat.add_sub_cancel, A008822.P15781935977594748314.a, A008822.P10157306821716189224.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008822

/-! ## A008822.P15396925851375422637

`4*n-(3-a(n-3))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A008822.P15396925851375422637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  (4 * n : ℤ) - (3 - a (n - 3))

end

end A008822.P15396925851375422637

namespace A008822

/-- `4*n-(3-a(n-3))` -/
def P15396925851375422637.Spec : Prop :=
  ∀ n, P15396925851375422637.a n = A008822 n

/-- Found by the tactic `generating_function`. -/
theorem P15396925851375422637.correct : P15396925851375422637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008822, Nat.add_sub_cancel, A008822.P15396925851375422637.a, A008822.P10157306821716189224.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008822

/-! ## A008822.P10764876094418682021

`∑[∑[a(n-3)²/2]]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A008822.P10764876094418682021
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f2 =>
  f2 (n - 3) ^ 2 / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008822.P10764876094418682021

namespace A008822

/-- `∑[∑[a(n-3)²/2]]` -/
def P10764876094418682021.Spec : Prop :=
  ∀ n, P10764876094418682021.a n = (A008822 n : ℚ)

end A008822

/-!
# A008823: Expansion of (1+2*x^3+x^5)/((1-x)^2*(1-x^5)).

The programs for A008823, the canonical program `A008823.P5156950442361125180` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008823 has offset 0).

The definition of A008823 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^3+x^5)/(1-2x+x^2-x^5+2x^6-x^7))` (program `A008823.P5156950442361125180`, by `A008823.P5156950442361125180.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008823.P11300983632514308695

`floor(n*(2*n+3)/5)+1`
-/

namespace A008823.P11300983632514308695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (2 * n + 3) : ℚ) / 5⌋ + 1

end

end A008823.P11300983632514308695

namespace A008823

/-- `floor(n*(2*n+3)/5)+1` -/
def P11300983632514308695.Spec : Prop :=
  ∀ n, P11300983632514308695.a n = A008823 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P11300983632514308695.correct : P11300983632514308695.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008823, Nat.add_sub_cancel, A008823.P11300983632514308695.a, A008823.P5156950442361125180.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 5 * k ∨ m = 5 * k + 1 ∨ m = 5 * k + 2 ∨ m = 5 * k + 3 ∨ m = 5 * k + 4 := ⟨m / 5, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A008823

/-! ## A008823.P5156950442361125180

`ogf((1+2x^3+x^5)/(1-2x+x^2-x^5+2x^6-x^7))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008823

/-- `ogf((1+2x^3+x^5)/(1-2x+x^2-x^5+2x^6-x^7))` -/
def P5156950442361125180.Spec : Prop :=
  ∀ n, P5156950442361125180.a n = A008823 n

theorem P5156950442361125180.correct : P5156950442361125180.Spec := by
  intro n
  simp only [A008823]

end A008823

/-! ## A008823.P12834402624760598279

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=6, a(4)=9, a(5)=14, a(6)=19`
-/

namespace A008823.P12834402624760598279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 6, 9, 14, 19] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A008823.P12834402624760598279

namespace A008823

/-- `2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` -/
def P12834402624760598279.Spec : Prop :=
  ∀ n, P12834402624760598279.a n = A008823 n

/-- Found by the tactic `generating_function`. -/
theorem P12834402624760598279.correct : P12834402624760598279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008823, Nat.add_sub_cancel, A008823.P12834402624760598279.a, A008823.P5156950442361125180.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008823

/-! ## A008823.P16083828428175142255

`∑[or(1, floor(4*n/5))]`
-/

namespace A008823.P16083828428175142255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊4 * ((n : ℚ) / 5)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P16083828428175142255

namespace A008823

/-- `∑[or(1, floor(4*n/5))]` -/
def P16083828428175142255.Spec : Prop :=
  ∀ n, P16083828428175142255.a n = A008823 n

end A008823

/-! ## A008823.P7314732048947812316

`ceil(C(2*(n+1), 2)/5)`
-/

namespace A008823.P7314732048947812316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (2 * (n + 1)) 2 : ℚ) / 5⌉

end

end A008823.P7314732048947812316

namespace A008823

/-- `ceil(C(2*(n+1), 2)/5)` -/
def P7314732048947812316.Spec : Prop :=
  ∀ n, P7314732048947812316.a n = A008823 n

end A008823

/-! ## A008823.P3177919399043181978

`ceil(∑[a(n-1)+8]/10)` with `a(0)=2`
-/

namespace A008823.P3177919399043181978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 10⌉

end

end A008823.P3177919399043181978

namespace A008823

/-- `ceil(∑[a(n-1)+8]/10)` -/
def P3177919399043181978.Spec : Prop :=
  ∀ n, P3177919399043181978.a n = A008823 n

end A008823

/-! ## A008823.P2314665913010891091

`∑[a(n-5)+4]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=3`
-/

namespace A008823.P2314665913010891091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 3, 3] fun n f1 =>
  f1 (n - 5) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P2314665913010891091

namespace A008823

/-- `∑[a(n-5)+4]` -/
def P2314665913010891091.Spec : Prop :=
  ∀ n, (P2314665913010891091.a n : ℤ) = A008823 n

end A008823

/-! ## A008823.P10196900719753625624

`∑[∑[floor(a(n-5))]]` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2, a(4)=0, a(5)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A008823.P10196900719753625624
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 2, 0, 2] fun n f2 =>
  f2 (n - 5)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P10196900719753625624

namespace A008823

/-- `∑[∑[floor(a(n-5))]]` -/
def P10196900719753625624.Spec : Prop :=
  ∀ n, (P10196900719753625624.a n : ℤ) = A008823 n

end A008823

/-! ## A008823.P5795054256757293666

`round((lcm(2*n+1, n+1)+2)/5)`
-/

namespace A008823.P5795054256757293666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lcm (2 * n + 1) (n + 1) + 2 : ℚ) / 5)

end

end A008823.P5795054256757293666

namespace A008823

/-- `round((lcm(2*n+1, n+1)+2)/5)` -/
def P5795054256757293666.Spec : Prop :=
  ∀ n, P5795054256757293666.a n = A008823 n

end A008823

/-! ## A008823.P5645175005542796365

`∑[2*A057354(n)+1]`
-/

namespace A008823.P5645175005542796365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057354 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P5645175005542796365

namespace A008823

/-- `∑[2*A057354(n)+1]` -/
def P5645175005542796365.Spec : Prop :=
  ∀ n, P5645175005542796365.a n = A008823 n

end A008823

/-! ## A008823.P11324013384996720521

`∑[A289195(n+2)-1]`
-/

namespace A008823.P11324013384996720521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289195 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P11324013384996720521

namespace A008823

/-- `∑[A289195(n+2)-1]` -/
def P11324013384996720521.Spec : Prop :=
  ∀ n, P11324013384996720521.a n = A008823 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11324013384996720521.correct : P11324013384996720521.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008823, Nat.add_sub_cancel, A008823.P11324013384996720521.f1, A008823.P11324013384996720521.a, A008823.P5156950442361125180.a, A289195, A289195.P9670692969625687094.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 0, 2, 0, 1] [1, -2, 1, 0, 0, -1, 2, -1] [1] [1, -2, 1, 0, 0, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A008823

/-! ## A008823.P8718514779631714602

`∑[A005408(A288156(n+2)-1)]`
-/

namespace A008823.P8718514779631714602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A288156 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P8718514779631714602

namespace A008823

/-- `∑[A005408(A288156(n+2)-1)]` -/
def P8718514779631714602.Spec : Prop :=
  ∀ n, P8718514779631714602.a n = A008823 n

end A008823

/-! ## A008823.P691811978856226291

`∑[2*(A002266(n+2)+A002266(n))+1]`
-/

namespace A008823.P691811978856226291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002266 (n + 2) + A002266 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P691811978856226291

namespace A008823

/-- `∑[2*(A002266(n+2)+A002266(n))+1]` -/
def P691811978856226291.Spec : Prop :=
  ∀ n, P691811978856226291.a n = A008823 n

end A008823

/-! ## A008823.P17746817778693337073

`∑[A130823(comp[6*n])]`
-/

namespace A008823.P17746817778693337073
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130823 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P17746817778693337073

namespace A008823

/-- `∑[A130823(comp[6*n])]` -/
def P17746817778693337073.Spec : Prop :=
  ∀ n, P17746817778693337073.a n = A008823 n

end A008823

/-! ## A008823.P2779984729441336096

`∑[A129756(2*A090223(n))]`
-/

namespace A008823.P2779984729441336096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129756 (2 * A090223 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P2779984729441336096

namespace A008823

/-- `∑[A129756(2*A090223(n))]` -/
def P2779984729441336096.Spec : Prop :=
  ∀ n, P2779984729441336096.a n = A008823 n

end A008823

/-! ## A008823.P18161783794087995598

`∑[A129756(A090223(2*n))]`
-/

namespace A008823.P18161783794087995598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129756 (A090223 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P18161783794087995598

namespace A008823

/-- `∑[A129756(A090223(2*n))]` -/
def P18161783794087995598.Spec : Prop :=
  ∀ n, P18161783794087995598.a n = A008823 n

end A008823

/-! ## A008823.P14171901195710414105

`∑[A130497(2*n)]`
-/

namespace A008823.P14171901195710414105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130497 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008823.P14171901195710414105

namespace A008823

/-- `∑[A130497(2*n)]` -/
def P14171901195710414105.Spec : Prop :=
  ∀ n, P14171901195710414105.a n = A008823 n

end A008823

/-! ## A008823.P11724940552997507682

`fp[fp[(n+1)*(2*n+1)/5]]`
-/

namespace A008823.P11724940552997507682
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (2 * n + 1) : ℚ) / 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A008823.P11724940552997507682

namespace A008823

/-- `fp[fp[(n+1)*(2*n+1)/5]]` -/
def P11724940552997507682.Spec : Prop :=
  ∀ n, (P11724940552997507682.a n : ℤ) = A008823 n

end A008823

/-! ## A008823.P2713503380866221683

`A286717(A008822(n))`
-/

namespace A008823.P2713503380866221683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286717 (A008822 n).toNat

end

end A008823.P2713503380866221683

namespace A008823

/-- `A286717(A008822(n))` -/
def P2713503380866221683.Spec : Prop :=
  ∀ n, P2713503380866221683.a n = A008823 n

end A008823

/-!
# A008824: Expansion of (1+2*x^4+x^7)/((1-x)^2*(1-x^7)).

The programs for A008824, the canonical program `A008824.P9552811610792364808` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008824 has offset 0).

The definition of A008824 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^4+x^7)/(1-2x+x^2-x^7+2x^8-x^9))` (program `A008824.P9552811610792364808`, by `A008824.P9552811610792364808.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008824.P9552811610792364808

`ogf((1+2x^4+x^7)/(1-2x+x^2-x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008824

/-- `ogf((1+2x^4+x^7)/(1-2x+x^2-x^7+2x^8-x^9))` -/
def P9552811610792364808.Spec : Prop :=
  ∀ n, P9552811610792364808.a n = A008824 n

theorem P9552811610792364808.correct : P9552811610792364808.Spec := by
  intro n
  simp only [A008824]

end A008824

/-! ## A008824.P2387225339466691368

`floor((2*n²+3*n+7+2*(floor((n-1)/7)-floor((n-2)/7)))/7)`
-/

namespace A008824.P2387225339466691368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n ^ 2 + 3 * n + 7 : ℤ) + 2 * (⌊((n : ℤ) - 1 : ℚ) / 7⌋ - ⌊((n : ℤ) - 2 : ℚ) / 7⌋) : ℚ) / 7⌋

end

end A008824.P2387225339466691368

namespace A008824

/-- `floor((2*n²+3*n+7+2*(floor((n-1)/7)-floor((n-2)/7)))/7)` -/
def P2387225339466691368.Spec : Prop :=
  ∀ n, P2387225339466691368.a n = A008824 n

end A008824

/-! ## A008824.P538544199472439890

`2*a(n-1)-a(n-2)+a(n-7)-2*a(n-8)+a(n-9)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=7, a(5)=10, a(6)=13, a(7)=18, a(8)=23`
-/

namespace A008824.P538544199472439890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 7, 10, 13, 18, 23] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 7) - 2 * a (n - 8) + a (n - 9)

end

end A008824.P538544199472439890

namespace A008824

/-- `2*a(n-1)-a(n-2)+a(n-7)-2*a(n-8)+a(n-9)` -/
def P538544199472439890.Spec : Prop :=
  ∀ n, P538544199472439890.a n = A008824 n

/-- Found by the tactic `generating_function`. -/
theorem P538544199472439890.correct : P538544199472439890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008824, Nat.add_sub_cancel, A008824.P538544199472439890.a, A008824.P9552811610792364808.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008824

/-! ## A008824.P17765012808802460301

`∑[or(1, A057358(n))]`
-/

namespace A008824.P17765012808802460301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A057358 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P17765012808802460301

namespace A008824

/-- `∑[or(1, A057358(n))]` -/
def P17765012808802460301.Spec : Prop :=
  ∀ n, P17765012808802460301.a n = A008824 n

end A008824

/-! ## A008824.P13935620243912061979

`∑[2*A057356(n)+1]`
-/

namespace A008824.P13935620243912061979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057356 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P13935620243912061979

namespace A008824

/-- `∑[2*A057356(n)+1]` -/
def P13935620243912061979.Spec : Prop :=
  ∀ n, P13935620243912061979.a n = A008824 n

end A008824

/-! ## A008824.P1607252737507054162

`2*A008739(n)-(n+1)`
-/

namespace A008824.P1607252737507054162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008739 n - (n + 1 : ℤ)

end

end A008824.P1607252737507054162

namespace A008824

/-- `2*A008739(n)-(n+1)` -/
def P1607252737507054162.Spec : Prop :=
  ∀ n, P1607252737507054162.a n = A008824 n

end A008824

/-! ## A008824.P16760126009735551402

`∑[A005408(A057356(n))]`
-/

namespace A008824.P16760126009735551402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A057356 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P16760126009735551402

namespace A008824

/-- `∑[A005408(A057356(n))]` -/
def P16760126009735551402.Spec : Prop :=
  ∀ n, P16760126009735551402.a n = A008824 n

end A008824

/-! ## A008824.P14233893678171419824

`∑[A004273(ceil(A004273(n+1)/7))]`
-/

namespace A008824.P14233893678171419824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 ⌈(A004273 (n + 1) : ℚ) / 7⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P14233893678171419824

namespace A008824

/-- `∑[A004273(ceil(A004273(n+1)/7))]` -/
def P14233893678171419824.Spec : Prop :=
  ∀ n, P14233893678171419824.a n = A008824 n

end A008824

/-! ## A008824.P5735828656411576656

`∑[A004396(n-A194515(n+2))]`
-/

namespace A008824.P5735828656411576656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 ((n : ℤ) - A194515 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P5735828656411576656

namespace A008824

/-- `∑[A004396(n-A194515(n+2))]` -/
def P5735828656411576656.Spec : Prop :=
  ∀ n, P5735828656411576656.a n = A008824 n

end A008824

/-! ## A008824.P13104304807315756337

`record[2*A008800(n)-A008619(n)]`
-/

namespace A008824.P13104304807315756337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008800 n - A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008824.P13104304807315756337

namespace A008824

/-- `record[2*A008800(n)-A008619(n)]` -/
def P13104304807315756337.Spec : Prop :=
  ∀ n, P13104304807315756337.a n = A008824 n

end A008824

/-! ## A008824.P16918012715652184096

`∑[or(1, A002265(A004775(2*(n+1))))]`
-/

namespace A008824.P16918012715652184096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A002265 (A004775 (2 * (n + 1))).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P16918012715652184096

namespace A008824

/-- `∑[or(1, A002265(A004775(2*(n+1))))]` -/
def P16918012715652184096.Spec : Prop :=
  ∀ n, P16918012715652184096.a n = A008824 n

end A008824

/-! ## A008824.P7215092592103802107

`∑[A130497(A194225(n+1)+n)]`
-/

namespace A008824.P7215092592103802107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130497 (A194225 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008824.P7215092592103802107

namespace A008824

/-- `∑[A130497(A194225(n+1)+n)]` -/
def P7215092592103802107.Spec : Prop :=
  ∀ n, P7215092592103802107.a n = A008824 n

end A008824

/-!
# A008825: Expansion of (1+2*x^5+x^9)/((1-x)^2*(1-x^9)).

The programs for A008825, the canonical program `A008825.P12974779536466113240` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008825 has offset 0).

The definition of A008825 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x^5+x^9)/(1-2x+x^2-x^9+2x^10-x^11))` (program `A008825.P12974779536466113240`, by `A008825.P12974779536466113240.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008825.P12974779536466113240

`ogf((1+2x^5+x^9)/(1-2x+x^2-x^9+2x^10-x^11))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008825

/-- `ogf((1+2x^5+x^9)/(1-2x+x^2-x^9+2x^10-x^11))` -/
def P12974779536466113240.Spec : Prop :=
  ∀ n, P12974779536466113240.a n = A008825 n

theorem P12974779536466113240.correct : P12974779536466113240.Spec := by
  intro n
  simp only [A008825]

end A008825

/-! ## A008825.P458373165120642461

`∑[2*floor(2*n/9)+1]`
-/

namespace A008825.P458373165120642461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(2 * n : ℚ) / 9⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008825.P458373165120642461

namespace A008825

/-- `∑[2*floor(2*n/9)+1]` -/
def P458373165120642461.Spec : Prop :=
  ∀ n, P458373165120642461.a n = A008825 n

end A008825

/-! ## A008825.P4707898994030679412

`2*A008740(n)-(n+1)`
-/

namespace A008825.P4707898994030679412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008740 n - (n + 1 : ℤ)

end

end A008825.P4707898994030679412

namespace A008825

/-- `2*A008740(n)-(n+1)` -/
def P4707898994030679412.Spec : Prop :=
  ∀ n, P4707898994030679412.a n = A008825 n

end A008825

/-! ## A008825.P11643052888813189007

`2*A025765(2*n)-(n+1)`
-/

namespace A008825.P11643052888813189007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025765 (2 * n) - (n + 1 : ℤ)

end

end A008825.P11643052888813189007

namespace A008825

/-- `2*A025765(2*n)-(n+1)` -/
def P11643052888813189007.Spec : Prop :=
  ∀ n, P11643052888813189007.a n = A008825 n

end A008825

/-! ## A008825.P15622151118370202473

`A004273(A008740(n))-n`
-/

namespace A008825.P15622151118370202473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A008740 n).toNat - (n : ℤ)

end

end A008825.P15622151118370202473

namespace A008825

/-- `A004273(A008740(n))-n` -/
def P15622151118370202473.Spec : Prop :=
  ∀ n, P15622151118370202473.a n = A008825 n

end A008825

/-! ## A008825.P7866631063571970029

`A008611(A001840(n)-n)+A001840(n)`
-/

namespace A008825.P7866631063571970029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A001840 n - (n : ℤ)).toNat + A001840 n

end

end A008825.P7866631063571970029

namespace A008825

/-- `A008611(A001840(n)-n)+A001840(n)` -/
def P7866631063571970029.Spec : Prop :=
  ∀ n, P7866631063571970029.a n = A008825 n

end A008825

/-! ## A008825.P18377413854355959989

`A014681(2*A008740(n))-n`
-/

namespace A008825.P18377413854355959989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (2 * A008740 n).toNat - (n : ℤ)

end

end A008825.P18377413854355959989

namespace A008825

/-- `A014681(2*A008740(n))-n` -/
def P18377413854355959989.Spec : Prop :=
  ∀ n, P18377413854355959989.a n = A008825 n

end A008825

/-! ## A008825.P12599188144484212942

`A008611(∑[A168056(n)]+1)`
-/

namespace A008825.P12599188144484212942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A008825.P12599188144484212942

namespace A008825

/-- `A008611(∑[A168056(n)]+1)` -/
def P12599188144484212942.Spec : Prop :=
  ∀ n, P12599188144484212942.a n = A008825 n

end A008825

/-! ## A008825.P13917527914069315988

`A194523((n+1)*Δ[n²])`
-/

namespace A008825.P13917527914069315988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194523 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A008825.P13917527914069315988

namespace A008825

/-- `A194523((n+1)*Δ[n²])` -/
def P13917527914069315988.Spec : Prop :=
  ∀ n, P13917527914069315988.a n = A008825 n

end A008825

/-! ## A008825.P2627215578461753262

`A047878(A047878((n+1)*(2*n+1)))`
-/

namespace A008825.P2627215578461753262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047878 (A047878 ((n + 1) * (2 * n + 1))).toNat

end

end A008825.P2627215578461753262

namespace A008825

/-- `A047878(A047878((n+1)*(2*n+1)))` -/
def P2627215578461753262.Spec : Prop :=
  ∀ n, P2627215578461753262.a n = A008825 n

end A008825

/-!
# A008827: Number of proper partitions of a set of n labeled elements.

The programs for A008827, the canonical program `A008827.P2396242748703230197` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008827 has offset 2).

The definition of A008827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008827.P2396242748703230197

`A000110(n+2)-2`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008827

/-- `A000110(n+2)-2` -/
def P2396242748703230197.Spec : Prop :=
  ∀ n, P2396242748703230197.a n = A008827 (n + 2)

theorem P2396242748703230197.correct : P2396242748703230197.Spec := by
  intro n
  simp only [A008827, Nat.add_sub_cancel]

end A008827

/-! ## A008827.P2702276218609817542

`∑[A005493(n)]-1`
-/

namespace A008827.P2702276218609817542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005493 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A008827.P2702276218609817542

namespace A008827

/-- `∑[A005493(n)]-1` -/
def P2702276218609817542.Spec : Prop :=
  ∀ n, P2702276218609817542.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P16337717897981285160

`A058692(2+n)-1`
-/

namespace A008827.P16337717897981285160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058692 (2 + n) - 1

end

end A008827.P16337717897981285160

namespace A008827

/-- `A058692(2+n)-1` -/
def P16337717897981285160.Spec : Prop :=
  ∀ n, P16337717897981285160.a n = A008827 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16337717897981285160.correct : P16337717897981285160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008827] [A008827.P16337717897981285160.a, A008827.P2396242748703230197.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A058692, A058692.P2647505408170049682.a]

end A008827

/-! ## A008827.P4689571732320300853

`∑[∑[A011965(n)]]-1`
-/

namespace A008827.P4689571732320300853
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A008827.P4689571732320300853

namespace A008827

/-- `∑[∑[A011965(n)]]-1` -/
def P4689571732320300853.Spec : Prop :=
  ∀ n, P4689571732320300853.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P5955813619700604421

`record[Δ[A283424(n)]-1]`
-/

namespace A008827.P5955813619700604421
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283424 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008827.P5955813619700604421

namespace A008827

/-- `record[Δ[A283424(n)]-1]` -/
def P5955813619700604421.Spec : Prop :=
  ∀ n, P5955813619700604421.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P5654087395592773102

`A011972(∑[n+1])-2`
-/

namespace A008827.P5654087395592773102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A008827.P5654087395592773102

namespace A008827

/-- `A011972(∑[n+1])-2` -/
def P5654087395592773102.Spec : Prop :=
  ∀ n, P5654087395592773102.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P12143188148613851825

`A095674(∑[n+1])-2`
-/

namespace A008827.P12143188148613851825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095674 (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A008827.P12143188148613851825

namespace A008827

/-- `A095674(∑[n+1])-2` -/
def P12143188148613851825.Spec : Prop :=
  ∀ n, P12143188148613851825.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P14036874023711767752

`A123346(∑[n+1])-2`
-/

namespace A008827.P14036874023711767752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123346 (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A008827.P14036874023711767752

namespace A008827

/-- `A123346(∑[n+1])-2` -/
def P14036874023711767752.Spec : Prop :=
  ∀ n, P14036874023711767752.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P16077730016129347240

`A283424(∑[n+1])-2`
-/

namespace A008827.P16077730016129347240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283424 (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A008827.P16077730016129347240

namespace A008827

/-- `A283424(∑[n+1])-2` -/
def P16077730016129347240.Spec : Prop :=
  ∀ n, P16077730016129347240.a n = A008827 (n + 2)

end A008827

/-! ## A008827.P4466105636586037042

`A398993(∑[n+1])-2`
-/

namespace A008827.P4466105636586037042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398993 (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A008827.P4466105636586037042

namespace A008827

/-- `A398993(∑[n+1])-2` -/
def P4466105636586037042.Spec : Prop :=
  ∀ n, P4466105636586037042.a n = A008827 (n + 2)

end A008827

/-!
# A008829: Smallest number a(n) formed from consecutive sequences of digits of Pi and satisfying a(n) > a(n-1); first 3 is omitted.

The programs for A008829, there is no canonical definition to state claims against.
-/

/-! ## A008829.P6189484873762037807

`A016062(n+1)%A074608(n)`
-/

namespace A008829.P6189484873762037807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016062 (n + 1)) (A074608 n)

end

end A008829.P6189484873762037807

/-! ## A008829.P3694375576645368367

`A016062(A077168(n))%A208126(2*(n+1))`
-/

namespace A008829.P3694375576645368367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016062 (A077168 n).toNat) (A208126 (2 * (n + 1)))

end

end A008829.P3694375576645368367

/-! ## A008829.P2401969592648217839

`A322920(A002998(n)+1)`
-/

namespace A008829.P2401969592648217839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322920 (A002998 n + 1).toNat

end

end A008829.P2401969592648217839

/-!
# A008831: Discrete logarithm of n to the base 2 modulo 13.

The programs for A008831, there is no canonical definition to state claims against.
-/

/-! ## A008831.P8741366759857280554

`A054503(n+23)`
-/

namespace A008831.P8741366759857280554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054503 (n + 23)

end

end A008831.P8741366759857280554

/-! ## A008831.P11539682432411196743

`fo[A036118(n)-1]`
-/

namespace A008831.P11539682432411196743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036118 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A008831.P11539682432411196743

/-! ## A008831.P17822588297752475032

`A053832(2*A002247(n))`
-/

namespace A008831.P17822588297752475032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053832 (2 * A002247 n).toNat

end

end A008831.P17822588297752475032

/-!
# A008832: Discrete logarithm of n to the base 2 modulo 19.

The programs for A008832, there is no canonical definition to state claims against.
-/

/-! ## A008832.P14836315930743453156

`A054503(n+51)`
-/

namespace A008832.P14836315930743453156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054503 (n + 51)

end

end A008832.P14836315930743453156

/-! ## A008832.P12269866483491355606

`fo[A036120(n)-1]`
-/

namespace A008832.P12269866483491355606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036120 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A008832.P12269866483491355606

/-! ## A008832.P2851044062018217250

`fo[A245234(a(n-1))]` with `a(0)=0`
-/

namespace A008832.P2851044062018217250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A245234 (f1 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A008832.P2851044062018217250

/-!
# A008833: Largest square dividing n.

The programs for A008833, the canonical program `A008833.P11016767941717339701` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008833 has offset 1).

The definition of A008833 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A008833.anchor (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, A008833 n = k ∧ IsGreatest {d : ℕ | d ∣ n ∧ IsSquare d} k` in `Proof.A008.A008833`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008833.P5515188948271298231

`A000188(n+1)²`
-/

namespace A008833.P5515188948271298231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1) ^ 2

end

end A008833.P5515188948271298231

namespace A008833

/-- `A000188(n+1)²` -/
def P5515188948271298231.Spec : Prop :=
  ∀ n, P5515188948271298231.a n = A008833 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5515188948271298231.correct : P5515188948271298231.Spec := by
  intro n
  simp only [A008833, Nat.add_sub_cancel, A008833.P5515188948271298231.a, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008833

/-! ## A008833.P18388074464065390543

`(n+1)/A007913(n+1)`
-/

namespace A008833.P18388074464065390543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007913 (n + 1) : ℚ)

end

end A008833.P18388074464065390543

namespace A008833

/-- `(n+1)/A007913(n+1)` -/
def P18388074464065390543.Spec : Prop :=
  ∀ n, P18388074464065390543.a n = (A008833 (n + 1) : ℚ)

end A008833

/-! ## A008833.P17580355989798021069

`A008836(n+1)*A358272(n+1)`
-/

namespace A008833.P17580355989798021069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A358272 (n + 1)

end

end A008833.P17580355989798021069

namespace A008833

/-- `A008836(n+1)*A358272(n+1)` -/
def P17580355989798021069.Spec : Prop :=
  ∀ n, P17580355989798021069.a n = A008833 (n + 1)

end A008833

/-! ## A008833.P11016767941717339701

`∏{p}[n+1, #^val(n+1, #²)]²`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008833

/-- `∏{p}[n+1, #^val(n+1, #²)]²` -/
def P11016767941717339701.Spec : Prop :=
  ∀ n, (P11016767941717339701.a n : ℤ) = A008833 (n + 1)

theorem P11016767941717339701.correct : P11016767941717339701.Spec := by
  intro n
  simp only [A008833, Nat.add_sub_cancel]

end A008833

/-! ## A008833.P4083068472753767560

`abs(A358272(n+1))`
-/

namespace A008833.P4083068472753767560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A358272 (n + 1)|

end

end A008833.P4083068472753767560

namespace A008833

/-- `abs(A358272(n+1))` -/
def P4083068472753767560.Spec : Prop :=
  ∀ n, P4083068472753767560.a n = A008833 (n + 1)

end A008833

/-! ## A008833.P4719878649102460917

`A336642(n+1)+1`
-/

namespace A008833.P4719878649102460917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336642 (n + 1) + 1

end

end A008833.P4719878649102460917

namespace A008833

/-- `A336642(n+1)+1` -/
def P4719878649102460917.Spec : Prop :=
  ∀ n, P4719878649102460917.a n = A008833 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4719878649102460917.correct : P4719878649102460917.Spec := by
  intro n
  simp only [A008833, Nat.add_sub_cancel, A008833.P4719878649102460917.a, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A336642, A336642.P17825345798901579858.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008833

/-! ## A008833.P1044673140552869220

`(A057918(n+1)+1)²`
-/

namespace A008833.P1044673140552869220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057918 (n + 1) + 1) ^ 2

end

end A008833.P1044673140552869220

namespace A008833

/-- `(A057918(n+1)+1)²` -/
def P1044673140552869220.Spec : Prop :=
  ∀ n, P1044673140552869220.a n = A008833 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1044673140552869220.correct : P1044673140552869220.Spec := by
  intro n
  simp only [A008833, Nat.add_sub_cancel, A008833.P1044673140552869220.a, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A057918, A057918.P8779601029509101892.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008833

/-! ## A008833.P1574588543027885388

`A337101(2*(n+1))²`
-/

namespace A008833.P1574588543027885388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (2 * (n + 1)) ^ 2

end

end A008833.P1574588543027885388

namespace A008833

/-- `A337101(2*(n+1))²` -/
def P1574588543027885388.Spec : Prop :=
  ∀ n, P1574588543027885388.a n = A008833 (n + 1)

end A008833

/-! ## A008833.P16603189035753301627

`(n+1)/Δ[A069891(n)]`
-/

namespace A008833.P16603189035753301627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069891 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A008833.P16603189035753301627

namespace A008833

/-- `(n+1)/Δ[A069891(n)]` -/
def P16603189035753301627.Spec : Prop :=
  ∀ n, P16603189035753301627.a n = (A008833 (n + 1) : ℚ)

end A008833

/-! ## A008833.P7790643254467112213

`1-A326055(n+1)+n`
-/

namespace A008833.P7790643254467112213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A326055 (n + 1) + (n : ℤ)

end

end A008833.P7790643254467112213

namespace A008833

/-- `1-A326055(n+1)+n` -/
def P7790643254467112213.Spec : Prop :=
  ∀ n, P7790643254467112213.a n = A008833 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7790643254467112213.correct : P7790643254467112213.Spec := by
  intro n
  simp only [A008833, Nat.add_sub_cancel, A008833.P7790643254467112213.a, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A326055, A326055.P11347868664017450431.a, A033879, A033879.P5965131822542929609.a, A326054, A326054.P11521875358712095530.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A326053, A326053.P16383788461503311404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008833

/-! ## A008833.P16147997459034043962

`gcd(n+1, A011264(n+1))`
-/

namespace A008833.P16147997459034043962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A011264 (n + 1))

end

end A008833.P16147997459034043962

namespace A008833

/-- `gcd(n+1, A011264(n+1))` -/
def P16147997459034043962.Spec : Prop :=
  ∀ n, (P16147997459034043962.a n : ℤ) = A008833 (n + 1)

end A008833

/-! ## A008833.P16751587648340455035

`A059479(n+1)%(n+2)`
-/

namespace A008833.P16751587648340455035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059479 (n + 1)) (n + 2 : ℤ)

end

end A008833.P16751587648340455035

namespace A008833

/-- `A059479(n+1)%(n+2)` -/
def P16751587648340455035.Spec : Prop :=
  ∀ n, P16751587648340455035.a n = A008833 (n + 1)

end A008833

/-! ## A008833.P3902203591710232992

`((n+1)/A019554(n+1))²`
-/

namespace A008833.P3902203591710232992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (A019554 (n + 1) : ℚ)) ^ 2

end

end A008833.P3902203591710232992

namespace A008833

/-- `((n+1)/A019554(n+1))²` -/
def P3902203591710232992.Spec : Prop :=
  ∀ n, P3902203591710232992.a n = (A008833 (n + 1) : ℚ)

end A008833

/-! ## A008833.P2013806240170222356

`(n+1)²/A053143(n+1)`
-/

namespace A008833.P2013806240170222356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A053143 (n + 1) : ℚ)

end

end A008833.P2013806240170222356

namespace A008833

/-- `(n+1)²/A053143(n+1)` -/
def P2013806240170222356.Spec : Prop :=
  ∀ n, P2013806240170222356.a n = (A008833 (n + 1) : ℚ)

end A008833

/-! ## A008833.P2115435529828218514

`(A355264(n+1)/(n+1))²`
-/

namespace A008833.P2115435529828218514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A355264 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A008833.P2115435529828218514

namespace A008833

/-- `(A355264(n+1)/(n+1))²` -/
def P2115435529828218514.Spec : Prop :=
  ∀ n, P2115435529828218514.a n = (A008833 (n + 1) : ℚ)

end A008833

/-! ## A008833.P17602318932240504765

`(n+1)/sqrt(A055491(n+1))`
-/

namespace A008833.P17602318932240504765
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.sqrt (A055491 (n + 1) : ℝ)

end

end A008833.P17602318932240504765

namespace A008833

/-- `(n+1)/sqrt(A055491(n+1))` -/
def P17602318932240504765.Spec : Prop :=
  ∀ n, P17602318932240504765.a n = (A008833 (n + 1) : ℝ)

end A008833

/-! ## A008833.P14432332572264304089

`(floor(sqrt(A336644(n+1)))+1)²`
-/

namespace A008833.P14432332572264304089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.sqrt (A336644 (n + 1)) + 1) ^ 2

end

end A008833.P14432332572264304089

namespace A008833

/-- `(floor(sqrt(A336644(n+1)))+1)²` -/
def P14432332572264304089.Spec : Prop :=
  ∀ n, P14432332572264304089.a n = A008833 (n + 1)

end A008833

/-! ## A008833.P7092283990830830573

`(n+1)/(n+1-A326128(n+1))`
-/

namespace A008833.P7092283990830830573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((n + 1 : ℤ) - A326128 (n + 1) : ℚ)

end

end A008833.P7092283990830830573

namespace A008833

/-- `(n+1)/(n+1-A326128(n+1))` -/
def P7092283990830830573.Spec : Prop :=
  ∀ n, P7092283990830830573.a n = (A008833 (n + 1) : ℚ)

end A008833

/-! ## A008833.P12818264783486864544

`A053143(A003557(n+1))`
-/

namespace A008833.P12818264783486864544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053143 (A003557 (n + 1)).toNat

end

end A008833.P12818264783486864544

namespace A008833

/-- `A053143(A003557(n+1))` -/
def P12818264783486864544.Spec : Prop :=
  ∀ n, P12818264783486864544.a n = A008833 (n + 1)

end A008833

/-! ## A008833.P7179250202040909996

`A162400(A235872(n+1))`
-/

namespace A008833.P7179250202040909996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162400 (A235872 (n + 1)).toNat

end

end A008833.P7179250202040909996

namespace A008833

/-- `A162400(A235872(n+1))` -/
def P7179250202040909996.Spec : Prop :=
  ∀ n, P7179250202040909996.a n = A008833 (n + 1)

end A008833

/-!
# A008834: Largest cube dividing n.

The programs for A008834, the canonical program `A008834.P8690349651579721460` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008834 has offset 1).

The definition of A008834 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050985, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A008834.P17208951749117866926

`A053150(n+1)^3`
-/

namespace A008834.P17208951749117866926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053150 (n + 1) ^ 3

end

end A008834.P17208951749117866926

namespace A008834

/-- `A053150(n+1)^3` -/
def P17208951749117866926.Spec : Prop :=
  ∀ n, P17208951749117866926.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P8690349651579721460

`(n+1)/A050985(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A008834

/-- `(n+1)/A050985(n+1)` -/
def P8690349651579721460.Spec : Prop :=
  ∀ n, P8690349651579721460.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P662402372870401432

`floor(root(A113061(n+1), 3))^3`
-/

namespace A008834.P662402372870401432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A113061 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋ ^ 3

end

end A008834.P662402372870401432

namespace A008834

/-- `floor(root(A113061(n+1), 3))^3` -/
def P662402372870401432.Spec : Prop :=
  ∀ n, P662402372870401432.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P3333416099961542784

`A000578(A053150(1+n))`
-/

namespace A008834.P3333416099961542784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A053150 (1 + n)).toNat

end

end A008834.P3333416099961542784

namespace A008834

/-- `A000578(A053150(1+n))` -/
def P3333416099961542784.Spec : Prop :=
  ∀ n, P3333416099961542784.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P11501643455476174711

`A053149(A062378(n+1))`
-/

namespace A008834.P11501643455476174711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053149 (A062378 (n + 1)).toNat

end

end A008834.P11501643455476174711

namespace A008834

/-- `A053149(A062378(n+1))` -/
def P11501643455476174711.Spec : Prop :=
  ∀ n, P11501643455476174711.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P16453124636625452000

`A048762(A113061(n+1))`
-/

namespace A008834.P16453124636625452000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048762 (A113061 (n + 1)).toNat

end

end A008834.P16453124636625452000

namespace A008834

/-- `A048762(A113061(n+1))` -/
def P16453124636625452000.Spec : Prop :=
  ∀ n, P16453124636625452000.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P8174401025222648235

`A000188(A000189(n+1))^3`
-/

namespace A008834.P8174401025222648235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A000189 (n + 1)).toNat ^ 3

end

end A008834.P8174401025222648235

namespace A008834

/-- `A000188(A000189(n+1))^3` -/
def P8174401025222648235.Spec : Prop :=
  ∀ n, P8174401025222648235.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P13105964636801903535

`A053149(n+1)/A056551(n+1)`
-/

namespace A008834.P13105964636801903535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053149 (n + 1) : ℚ) / (A056551 (n + 1) : ℚ)

end

end A008834.P13105964636801903535

namespace A008834

/-- `A053149(n+1)/A056551(n+1)` -/
def P13105964636801903535.Spec : Prop :=
  ∀ n, P13105964636801903535.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P4849951431809858168

`A159253(n+1)/A048798(n+1)`
-/

namespace A008834.P4849951431809858168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159253 (n + 1) : ℚ) / (A048798 (n + 1) : ℚ)

end

end A008834.P4849951431809858168

namespace A008834

/-- `A159253(n+1)/A048798(n+1)` -/
def P4849951431809858168.Spec : Prop :=
  ∀ n, P4849951431809858168.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P5644063140817619771

`A008833(A000189(n+1))*A053150(n+1)`
-/

namespace A008834.P5644063140817619771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A000189 (n + 1)).toNat * A053150 (n + 1)

end

end A008834.P5644063140817619771

namespace A008834

/-- `A008833(A000189(n+1))*A053150(n+1)` -/
def P5644063140817619771.Spec : Prop :=
  ∀ n, P5644063140817619771.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P9286591195933814852

`A053149(n+1)/A053149(A056552(n+1))`
-/

namespace A008834.P9286591195933814852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053149 (n + 1) : ℚ) / (A053149 (A056552 (n + 1)).toNat : ℚ)

end

end A008834.P9286591195933814852

namespace A008834

/-- `A053149(n+1)/A053149(A056552(n+1))` -/
def P9286591195933814852.Spec : Prop :=
  ∀ n, P9286591195933814852.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P8453411891508682015

`A008833(A053150(n+1)²)*A053150(n+1)`
-/

namespace A008834.P8453411891508682015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A053150 (n + 1) ^ 2).toNat * A053150 (n + 1)

end

end A008834.P8453411891508682015

namespace A008834

/-- `A008833(A053150(n+1)²)*A053150(n+1)` -/
def P8453411891508682015.Spec : Prop :=
  ∀ n, P8453411891508682015.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P13474330330595658100

`A000290(A053150(n+1)²)/A053150(n+1)`
-/

namespace A008834.P13474330330595658100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000290 (A053150 (n + 1) ^ 2).toNat : ℚ) / (A053150 (n + 1) : ℚ)

end

end A008834.P13474330330595658100

namespace A008834

/-- `A000290(A053150(n+1)²)/A053150(n+1)` -/
def P13474330330595658100.Spec : Prop :=
  ∀ n, P13474330330595658100.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P16037354710366997097

`A019555(n+1)/A056551(n+1)*A019555(n+1)²`
-/

namespace A008834.P16037354710366997097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019555 (n + 1) : ℚ) / (A056551 (n + 1) : ℚ) * (A019555 (n + 1) ^ 2 : ℚ)

end

end A008834.P16037354710366997097

namespace A008834

/-- `A019555(n+1)/A056551(n+1)*A019555(n+1)²` -/
def P16037354710366997097.Spec : Prop :=
  ∀ n, P16037354710366997097.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P4444723868328006620

`A008833(A053150(n+1)²²)/A053150(n+1)`
-/

namespace A008834.P4444723868328006620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008833 ((A053150 (n + 1) ^ 2) ^ 2).toNat : ℚ) / (A053150 (n + 1) : ℚ)

end

end A008834.P4444723868328006620

namespace A008834

/-- `A008833(A053150(n+1)²²)/A053150(n+1)` -/
def P4444723868328006620.Spec : Prop :=
  ∀ n, P4444723868328006620.a n = (A008834 (n + 1) : ℚ)

end A008834

/-! ## A008834.P16374720336366021379

`A000190(A053150(n+1)²²)`
-/

namespace A008834.P16374720336366021379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000190 ((A053150 (n + 1) ^ 2) ^ 2).toNat

end

end A008834.P16374720336366021379

namespace A008834

/-- `A000190(A053150(n+1)²²)` -/
def P16374720336366021379.Spec : Prop :=
  ∀ n, P16374720336366021379.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P11007081774497256265

`A050985(A062378(n+1)²)*A062378(n+1)`
-/

namespace A008834.P11007081774497256265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050985 (A062378 (n + 1) ^ 2).toNat * A062378 (n + 1)

end

end A008834.P11007081774497256265

namespace A008834

/-- `A050985(A062378(n+1)²)*A062378(n+1)` -/
def P11007081774497256265.Spec : Prop :=
  ∀ n, P11007081774497256265.a n = A008834 (n + 1)

end A008834

/-! ## A008834.P16090846291445877206

`(n+1)/A048798((n+1)²)`
-/

namespace A008834.P16090846291445877206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A048798 ((n + 1) ^ 2) : ℚ)

end

end A008834.P16090846291445877206

namespace A008834

/-- `(n+1)/A048798((n+1)²)` -/
def P16090846291445877206.Spec : Prop :=
  ∀ n, P16090846291445877206.a n = (A008834 (n + 1) : ℚ)

end A008834

/-!
# A008835: Largest 4th power dividing n.

The programs for A008835, the canonical program `A008835.P7771124106947273383` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008835 has offset 1).

The definition of A008835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008835.P14671041504740576390

`A053164(n+1)^4`
-/

namespace A008835.P14671041504740576390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053164 (n + 1) ^ 4

end

end A008835.P14671041504740576390

namespace A008835

/-- `A053164(n+1)^4` -/
def P14671041504740576390.Spec : Prop :=
  ∀ n, P14671041504740576390.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P15108577995653560625

`(n+1)/A053165(n+1)`
-/

namespace A008835.P15108577995653560625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A053165 (n + 1) : ℚ)

end

end A008835.P15108577995653560625

namespace A008835

/-- `(n+1)/A053165(n+1)` -/
def P15108577995653560625.Spec : Prop :=
  ∀ n, P15108577995653560625.a n = (A008835 (n + 1) : ℚ)

end A008835

/-! ## A008835.P7771124106947273383

`A000188(A000188(n+1))^4`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008835

/-- `A000188(A000188(n+1))^4` -/
def P7771124106947273383.Spec : Prop :=
  ∀ n, P7771124106947273383.a n = A008835 (n + 1)

theorem P7771124106947273383.correct : P7771124106947273383.Spec := by
  intro n
  simp only [A008835, Nat.add_sub_cancel]

end A008835

/-! ## A008835.P5498901113625346321

`A053164(abs(1-n)+2)²²`
-/

namespace A008835.P5498901113625346321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A053164 (|1 - (n : ℤ)| + 2).toNat ^ 2) ^ 2

end

end A008835.P5498901113625346321

namespace A008835

/-- `A053164(abs(1-n)+2)²²` -/
def P5498901113625346321.Spec : Prop :=
  ∀ n, P5498901113625346321.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P9834256045396494153

`A053167(A062379(n+1))`
-/

namespace A008835.P9834256045396494153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053167 (A062379 (n + 1)).toNat

end

end A008835.P9834256045396494153

namespace A008835

/-- `A053167(A062379(n+1))` -/
def P9834256045396494153.Spec : Prop :=
  ∀ n, P9834256045396494153.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P12221801993522565320

`A008833(A000188(n+1))²`
-/

namespace A008835.P12221801993522565320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A000188 (n + 1)).toNat ^ 2

end

end A008835.P12221801993522565320

namespace A008835

/-- `A008833(A000188(n+1))²` -/
def P12221801993522565320.Spec : Prop :=
  ∀ n, P12221801993522565320.a n = A008835 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12221801993522565320.correct : P12221801993522565320.Spec := by
  intro n
  simp only [A008835, Nat.add_sub_cancel, A008835.P12221801993522565320.a, A008835.P7771124106947273383.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008835

/-! ## A008835.P11603707988553059738

`A053150(A000190(n+1))²²`
-/

namespace A008835.P11603707988553059738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A053150 (A000190 (n + 1)).toNat ^ 2) ^ 2

end

end A008835.P11603707988553059738

namespace A008835

/-- `A053150(A000190(n+1))²²` -/
def P11603707988553059738.Spec : Prop :=
  ∀ n, P11603707988553059738.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P6628274187775049532

`A008833(sqrt(A008833(n+1)))²`
-/

namespace A008835.P6628274187775049532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (SequenceMachineLib.roundAway (Real.sqrt (A008833 (n + 1) : ℝ))).toNat ^ 2

end

end A008835.P6628274187775049532

namespace A008835

/-- `A008833(sqrt(A008833(n+1)))²` -/
def P6628274187775049532.Spec : Prop :=
  ∀ n, P6628274187775049532.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P11987974570771003158

`A053167(n+1)/A056553(n+1)`
-/

namespace A008835.P11987974570771003158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053167 (n + 1) : ℚ) / (A056553 (n + 1) : ℚ)

end

end A008835.P11987974570771003158

namespace A008835

/-- `A053167(n+1)/A056553(n+1)` -/
def P11987974570771003158.Spec : Prop :=
  ∀ n, P11987974570771003158.a n = (A008835 (n + 1) : ℚ)

end A008835

/-! ## A008835.P17072155153113409986

`A008833(n+1)/A335324(n+1)`
-/

namespace A008835.P17072155153113409986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008833 (n + 1) : ℚ) / (A335324 (n + 1) : ℚ)

end

end A008835.P17072155153113409986

namespace A008835

/-- `A008833(n+1)/A335324(n+1)` -/
def P17072155153113409986.Spec : Prop :=
  ∀ n, P17072155153113409986.a n = (A008835 (n + 1) : ℚ)

end A008835

/-! ## A008835.P3825341841409284441

`A000290(A000188(A000188(n+1))²)`
-/

namespace A008835.P3825341841409284441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A000188 (A000188 (n + 1)).toNat ^ 2).toNat

end

end A008835.P3825341841409284441

namespace A008835

/-- `A000290(A000188(A000188(n+1))²)` -/
def P3825341841409284441.Spec : Prop :=
  ∀ n, P3825341841409284441.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P5048091345394467334

`A053164(lcm(2, 1+n))²²`
-/

namespace A008835.P5048091345394467334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A053164 (Nat.lcm 2 (1 + n)) ^ 2) ^ 2

end

end A008835.P5048091345394467334

namespace A008835

/-- `A053164(lcm(2, 1+n))²²` -/
def P5048091345394467334.Spec : Prop :=
  ∀ n, P5048091345394467334.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P10364176955270347350

`A008833(A057918(A072905(n+1)))²`
-/

namespace A008835.P10364176955270347350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A057918 (A072905 (n + 1)).toNat).toNat ^ 2

end

end A008835.P10364176955270347350

namespace A008835

/-- `A008833(A057918(A072905(n+1)))²` -/
def P10364176955270347350.Spec : Prop :=
  ∀ n, P10364176955270347350.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P10352891365255708957

`A353897(A366906(A353897(n+1))²)`
-/

namespace A008835.P10352891365255708957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353897 (A366906 (A353897 (n + 1)).toNat ^ 2).toNat

end

end A008835.P10352891365255708957

namespace A008835

/-- `A353897(A366906(A353897(n+1))²)` -/
def P10352891365255708957.Spec : Prop :=
  ∀ n, P10352891365255708957.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P17925546380919984679

`A062379(A372329(n+1))`
-/

namespace A008835.P17925546380919984679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062379 (A372329 (n + 1)).toNat

end

end A008835.P17925546380919984679

namespace A008835

/-- `A062379(A372329(n+1))` -/
def P17925546380919984679.Spec : Prop :=
  ∀ n, P17925546380919984679.a n = A008835 (n + 1)

end A008835

/-! ## A008835.P7093867567522192382

`gcd(A034386(n), A062379(n+1))²²`
-/

namespace A008835.P7093867567522192382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A034386 n) (A062379 (n + 1)) ^ 2) ^ 2

end

end A008835.P7093867567522192382

namespace A008835

/-- `gcd(A034386(n), A062379(n+1))²²` -/
def P7093867567522192382.Spec : Prop :=
  ∀ n, (P7093867567522192382.a n : ℤ) = A008835 (n + 1)

end A008835

/-! ## A008835.P13823680686613787738

`gcd(A000188(A000188(n+1)), A068510(n+1))²²`
-/

namespace A008835.P13823680686613787738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000188 (A000188 (n + 1)).toNat) (A068510 (n + 1)) ^ 2) ^ 2

end

end A008835.P13823680686613787738

namespace A008835

/-- `gcd(A000188(A000188(n+1)), A068510(n+1))²²` -/
def P13823680686613787738.Spec : Prop :=
  ∀ n, (P13823680686613787738.a n : ℤ) = A008835 (n + 1)

end A008835

/-! ## A008835.P2036313239564564121

`A008833(A015053((n+1)²))²`
-/

namespace A008835.P2036313239564564121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A015053 ((n + 1) ^ 2)).toNat ^ 2

end

end A008835.P2036313239564564121

namespace A008835

/-- `A008833(A015053((n+1)²))²` -/
def P2036313239564564121.Spec : Prop :=
  ∀ n, P2036313239564564121.a n = A008835 (n + 1)

end A008835

/-!
# A008836: Liouville's function lambda(n) = (-1)^k, where k is number of primes dividing n (counted with multiplicity).

The programs for A008836, the canonical program `A008836.P691704047226663751` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008836 has offset 1).

The definition of A008836 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A008836.anchor (n : ℕ) (hn : 1 ≤ n) : A008836 n = (-1) ^ ArithmeticFunction.cardFactors n` in `Proof.A008.A008836`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008836.P5894594435870694106

`(-1)^A001222(n+1)`
-/

namespace A008836.P5894594435870694106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A008836.P5894594435870694106

namespace A008836

/-- `(-1)^A001222(n+1)` -/
def P5894594435870694106.Spec : Prop :=
  ∀ n, P5894594435870694106.a n = (A008836 (n + 1) : ℚ)

end A008836

/-! ## A008836.P14902213906470334901

`(-1)^A063647(n+1)`
-/

namespace A008836.P14902213906470334901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A063647 (n + 1) : ℤ)

end

end A008836.P14902213906470334901

namespace A008836

/-- `(-1)^A063647(n+1)` -/
def P14902213906470334901.Spec : Prop :=
  ∀ n, P14902213906470334901.a n = (A008836 (n + 1) : ℚ)

end A008836

/-! ## A008836.P564945464804038574

`(-1)^A349905(n+1)`
-/

namespace A008836.P564945464804038574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A349905 (n + 1) : ℤ)

end

end A008836.P564945464804038574

namespace A008836

/-- `(-1)^A349905(n+1)` -/
def P564945464804038574.Spec : Prop :=
  ∀ n, P564945464804038574.a n = (A008836 (n + 1) : ℚ)

end A008836

/-! ## A008836.P27336495734811074

`1-2*A066829(n+1)`
-/

namespace A008836.P27336495734811074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 2 * A066829 (n + 1)

end

end A008836.P27336495734811074

namespace A008836

/-- `1-2*A066829(n+1)` -/
def P27336495734811074.Spec : Prop :=
  ∀ n, P27336495734811074.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P691704047226663751

`A033999(A001222(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008836

/-- `A033999(A001222(n+1))` -/
def P691704047226663751.Spec : Prop :=
  ∀ n, P691704047226663751.a n = A008836 (n + 1)

theorem P691704047226663751.correct : P691704047226663751.Spec := by
  intro n
  simp only [A008836, Nat.add_sub_cancel]

end A008836

/-! ## A008836.P234322375893736165

`A101455(A048691(n+1))`
-/

namespace A008836.P234322375893736165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 (A048691 (n + 1)).toNat

end

end A008836.P234322375893736165

namespace A008836

/-- `A101455(A048691(n+1))` -/
def P234322375893736165.Spec : Prop :=
  ∀ n, P234322375893736165.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P1813765461151300418

`∑{d}[n+1, A008683(#)*A010052((n+1)/#)]`
-/

namespace A008836.P1813765461151300418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A010052 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A008836.P1813765461151300418

namespace A008836

/-- `∑{d}[n+1, A008683(#)*A010052((n+1)/#)]` -/
def P1813765461151300418.Spec : Prop :=
  ∀ n, P1813765461151300418.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P787011649514575179

`sin(A000005((n+1)²)*π/2)`
-/

namespace A008836.P787011649514575179
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin ((A000005 ((n + 1) ^ 2) : ℝ) * Real.pi / 2)

end

end A008836.P787011649514575179

namespace A008836

/-- `sin(A000005((n+1)²)*π/2)` -/
def P787011649514575179.Spec : Prop :=
  ∀ n, P787011649514575179.a n = (A008836 (n + 1) : ℝ)

end A008836

/-! ## A008836.P14536442311295569384

`(-1)^∑{e}[n+1, #]`
-/

namespace A008836.P14536442311295569384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A008836.P14536442311295569384

namespace A008836

/-- `(-1)^∑{e}[n+1, #]` -/
def P14536442311295569384.Spec : Prop :=
  ∀ n, P14536442311295569384.a n = A008836 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14536442311295569384.correct : P14536442311295569384.Spec := by
  sequence_tactic Tactics.offset_window_closers [A008836] [A008836.P14536442311295569384.f1, A008836.P14536442311295569384.a, A008836.P691704047226663751.a] []

end A008836

/-! ## A008836.P15020497736794528185

`∏{e}[n+1, (-1)^#]`
-/

namespace A008836.P15020497736794528185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-1) ^ Nat.factorization (f1 n) p

end

end A008836.P15020497736794528185

namespace A008836

/-- `∏{e}[n+1, (-1)^#]` -/
def P15020497736794528185.Spec : Prop :=
  ∀ n, P15020497736794528185.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P10875089467223035615

`cos(π*∑{e}[n+1, #])`
-/

namespace A008836.P10875089467223035615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (Real.pi * ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℝ))

end

end A008836.P10875089467223035615

namespace A008836

/-- `cos(π*∑{e}[n+1, #])` -/
def P10875089467223035615.Spec : Prop :=
  ∀ n, P10875089467223035615.a n = (A008836 (n + 1) : ℝ)

end A008836

/-! ## A008836.P572044113209281894

`(-1)^∑{p}[n+1, val(n+1, #)]`
-/

namespace A008836.P572044113209281894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p)

end

end A008836.P572044113209281894

namespace A008836

/-- `(-1)^∑{p}[n+1, val(n+1, #)]` -/
def P572044113209281894.Spec : Prop :=
  ∀ n, P572044113209281894.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P7903070260427854945

`∏{p}[n+1, (-1)^val(n+1, #)]`
-/

namespace A008836.P7903070260427854945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-1) ^ SequenceMachineLib.valuation (n + 1) p

end

end A008836.P7903070260427854945

namespace A008836

/-- `∏{p}[n+1, (-1)^val(n+1, #)]` -/
def P7903070260427854945.Spec : Prop :=
  ∀ n, P7903070260427854945.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P12013103800876968028

`Δ[A002819(n)]`
-/

namespace A008836.P12013103800876968028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002819 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008836.P12013103800876968028

namespace A008836

/-- `Δ[A002819(n)]` -/
def P12013103800876968028.Spec : Prop :=
  ∀ n, P12013103800876968028.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P3487977010660672242

`A114006(n+1)%2`
-/

namespace A008836.P3487977010660672242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A114006 (n + 1)) 2

end

end A008836.P3487977010660672242

namespace A008836

/-- `A114006(n+1)%2` -/
def P3487977010660672242.Spec : Prop :=
  ∀ n, P3487977010660672242.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P12564774637507281027

`∑{d}[n+1, A158522(#)]`
-/

namespace A008836.P12564774637507281027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A158522 d

end

end A008836.P12564774637507281027

namespace A008836

/-- `∑{d}[n+1, A158522(#)]` -/
def P12564774637507281027.Spec : Prop :=
  ∀ n, P12564774637507281027.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P6221069006615236694

`A015111(∑{e}[n+1, #])`
-/

namespace A008836.P6221069006615236694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015111 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A008836.P6221069006615236694

namespace A008836

/-- `A015111(∑{e}[n+1, #])` -/
def P6221069006615236694.Spec : Prop :=
  ∀ n, P6221069006615236694.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P14411713839024168050

`2*A065043(n+1)-1`
-/

namespace A008836.P14411713839024168050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A065043 (n + 1) - 1

end

end A008836.P14411713839024168050

namespace A008836

/-- `2*A065043(n+1)-1` -/
def P14411713839024168050.Spec : Prop :=
  ∀ n, P14411713839024168050.a n = A008836 (n + 1)

end A008836

/-! ## A008836.P1157830571576227944

`2*A007421(n+1)-3`
-/

namespace A008836.P1157830571576227944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007421 (n + 1) - 3

end

end A008836.P1157830571576227944

namespace A008836

/-- `2*A007421(n+1)-3` -/
def P1157830571576227944.Spec : Prop :=
  ∀ n, P1157830571576227944.a n = A008836 (n + 1)

end A008836

/-!
# A008837: a(n) = p*(p-1)/2 for p = prime(n).

The programs for A008837, the canonical program `A008837.P8759727606906235899` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008837 has offset 1).

The definition of A008837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008837.P3113593992669403895

`A036689(n+1)/2`
-/

namespace A008837.P3113593992669403895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036689 (n + 1) : ℚ) / 2

end

end A008837.P3113593992669403895

namespace A008837

/-- `A036689(n+1)/2` -/
def P3113593992669403895.Spec : Prop :=
  ∀ n, P3113593992669403895.a n = (A008837 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3113593992669403895.correct : P3113593992669403895.Spec := by
  intro n
  simp only [A008837, Nat.add_sub_cancel, A008837.P3113593992669403895.a, A008837.P8759727606906235899.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000217, A000217.P10269402890581615239.a, A036689, A036689.P7293150385208763651.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008837

/-! ## A008837.P7805681751455185992

`C(A000040(n+1), 2)`
-/

namespace A008837.P7805681751455185992
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000040 (n + 1)).toNat 2

end

end A008837.P7805681751455185992

namespace A008837

/-- `C(A000040(n+1), 2)` -/
def P7805681751455185992.Spec : Prop :=
  ∀ n, (P7805681751455185992.a n : ℤ) = A008837 (n + 1)

end A008837

/-! ## A008837.P5068420754495113787

`A000040(n+1)*(A000040(n+1)-1)/2`
-/

namespace A008837.P5068420754495113787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) * (A000040 (n + 1) - 1) : ℚ) / 2

end

end A008837.P5068420754495113787

namespace A008837

/-- `A000040(n+1)*(A000040(n+1)-1)/2` -/
def P5068420754495113787.Spec : Prop :=
  ∀ n, P5068420754495113787.a n = (A008837 (n + 1) : ℚ)

end A008837

/-! ## A008837.P765472630740519351

`(A000010(A000040(n+1))²+A000010(A000040(n+1)))/2`
-/

namespace A008837.P765472630740519351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A000040 (n + 1)).toNat ^ 2 + A000010 (A000040 (n + 1)).toNat : ℚ) / 2

end

end A008837.P765472630740519351

namespace A008837

/-- `(A000010(A000040(n+1))²+A000010(A000040(n+1)))/2` -/
def P765472630740519351.Spec : Prop :=
  ∀ n, P765472630740519351.a n = (A008837 (n + 1) : ℚ)

end A008837

/-! ## A008837.P8759727606906235899

`A000217(A000040(n+1)-1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008837

/-- `A000217(A000040(n+1)-1)` -/
def P8759727606906235899.Spec : Prop :=
  ∀ n, P8759727606906235899.a n = A008837 (n + 1)

theorem P8759727606906235899.correct : P8759727606906235899.Spec := by
  intro n
  simp only [A008837, Nat.add_sub_cancel]

end A008837

/-! ## A008837.P5733528898262288727

`1/2*A072230(A000040(n+1))`
-/

namespace A008837.P5733528898262288727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A072230 (A000040 (n + 1)).toNat : ℚ)

end

end A008837.P5733528898262288727

namespace A008837

/-- `1/2*A072230(A000040(n+1))` -/
def P5733528898262288727.Spec : Prop :=
  ∀ n, P5733528898262288727.a n = (A008837 (n + 1) : ℚ)

end A008837

/-! ## A008837.P18201824864234310197

`∑[A371201(n)]`
-/

namespace A008837.P18201824864234310197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371201 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008837.P18201824864234310197

namespace A008837

/-- `∑[A371201(n)]` -/
def P18201824864234310197.Spec : Prop :=
  ∀ n, P18201824864234310197.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P579232509845878756

`C(Δ[A007504(n)], 2)`
-/

namespace A008837.P579232509845878756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2

end

end A008837.P579232509845878756

namespace A008837

/-- `C(Δ[A007504(n)], 2)` -/
def P579232509845878756.Spec : Prop :=
  ∀ n, (P579232509845878756.a n : ℤ) = A008837 (n + 1)

end A008837

/-! ## A008837.P7098505885209311422

`C(p?[A259153(n)], 2)`
-/

namespace A008837.P7098505885209311422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 2

end

end A008837.P7098505885209311422

namespace A008837

/-- `C(p?[A259153(n)], 2)` -/
def P7098505885209311422.Spec : Prop :=
  ∀ n, (P7098505885209311422.a n : ℤ) = A008837 (n + 1)

end A008837

/-! ## A008837.P4139391275282803108

`A072205(n+1)-1`
-/

namespace A008837.P4139391275282803108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072205 (n + 1) - 1

end

end A008837.P4139391275282803108

namespace A008837

/-- `A072205(n+1)-1` -/
def P4139391275282803108.Spec : Prop :=
  ∀ n, P4139391275282803108.a n = A008837 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4139391275282803108.correct : P4139391275282803108.Spec := by
  intro n
  simp only [A008837, Nat.add_sub_cancel, A008837.P4139391275282803108.a, A008837.P8759727606906235899.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000217, A000217.P10269402890581615239.a, A072205, A072205.P4241057387685092381.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008837

/-! ## A008837.P16528543018983082094

`A179545(n+1)/3`
-/

namespace A008837.P16528543018983082094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179545 (n + 1) : ℚ) / 3

end

end A008837.P16528543018983082094

namespace A008837

/-- `A179545(n+1)/3` -/
def P16528543018983082094.Spec : Prop :=
  ∀ n, P16528543018983082094.a n = (A008837 (n + 1) : ℚ)

end A008837

/-! ## A008837.P14410920590103501229

`C(sqrt(A001248(n+1)), 2)`
-/

namespace A008837.P14410920590103501229
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ))).toNat 2

end

end A008837.P14410920590103501229

namespace A008837

/-- `C(sqrt(A001248(n+1)), 2)` -/
def P14410920590103501229.Spec : Prop :=
  ∀ n, (P14410920590103501229.a n : ℤ) = A008837 (n + 1)

end A008837

/-! ## A008837.P7725641575114963730

`ceil(A306190(n+1)/2)`
-/

namespace A008837.P7725641575114963730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A306190 (n + 1) : ℚ) / 2⌉

end

end A008837.P7725641575114963730

namespace A008837

/-- `ceil(A306190(n+1)/2)` -/
def P7725641575114963730.Spec : Prop :=
  ∀ n, P7725641575114963730.a n = A008837 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7725641575114963730.correct : P7725641575114963730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008837] [A008837.P7725641575114963730.a, A008837.P8759727606906235899.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000217, A000217.P10269402890581615239.a, A306190, A306190.P7131160644180957095.a, A036689, A036689.P7293150385208763651.a]

end A008837

/-! ## A008837.P12464381424495774329

`(A119959(n+1)-1)/2`
-/

namespace A008837.P12464381424495774329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119959 (n + 1) - 1 : ℚ) / 2

end

end A008837.P12464381424495774329

namespace A008837

/-- `(A119959(n+1)-1)/2` -/
def P12464381424495774329.Spec : Prop :=
  ∀ n, P12464381424495774329.a n = (A008837 (n + 1) : ℚ)

end A008837

/-! ## A008837.P4779510920809546575

`A045717(n+1)+A007504(n)`
-/

namespace A008837.P4779510920809546575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045717 (n + 1) + A007504 n

end

end A008837.P4779510920809546575

namespace A008837

/-- `A045717(n+1)+A007504(n)` -/
def P4779510920809546575.Spec : Prop :=
  ∀ n, P4779510920809546575.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P2322005851068919362

`A079725(n+1)+A014284(n+1)`
-/

namespace A008837.P2322005851068919362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079725 (n + 1) + A014284 (n + 1)

end

end A008837.P2322005851068919362

namespace A008837

/-- `A079725(n+1)+A014284(n+1)` -/
def P2322005851068919362.Spec : Prop :=
  ∀ n, P2322005851068919362.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P7876594673218253534

`A125615(n+1)+A076409(n+1)`
-/

namespace A008837.P7876594673218253534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125615 (n + 1) + A076409 (n + 1)

end

end A008837.P7876594673218253534

namespace A008837

/-- `A125615(n+1)+A076409(n+1)` -/
def P7876594673218253534.Spec : Prop :=
  ∀ n, P7876594673218253534.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P2152140275108439258

`A034953(n+1)-A000040(n+1)`
-/

namespace A008837.P2152140275108439258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 1) - A000040 (n + 1)

end

end A008837.P2152140275108439258

namespace A008837

/-- `A034953(n+1)-A000040(n+1)` -/
def P2152140275108439258.Spec : Prop :=
  ∀ n, P2152140275108439258.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P13134162688387135606

`A001248(n+1)-A034953(n+1)`
-/

namespace A008837.P13134162688387135606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) - A034953 (n + 1)

end

end A008837.P13134162688387135606

namespace A008837

/-- `A001248(n+1)-A034953(n+1)` -/
def P13134162688387135606.Spec : Prop :=
  ∀ n, P13134162688387135606.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P8464189913484495837

`A116995(n+1)-A001248(n+1)`
-/

namespace A008837.P8464189913484495837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116995 (n + 1) - A001248 (n + 1)

end

end A008837.P8464189913484495837

namespace A008837

/-- `A116995(n+1)-A001248(n+1)` -/
def P8464189913484495837.Spec : Prop :=
  ∀ n, P8464189913484495837.a n = A008837 (n + 1)

end A008837

/-! ## A008837.P8047744370832424875

`record[∏{p}[2*n+1, C(#, 2)]]`
-/

namespace A008837.P8047744370832424875
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.choose p 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008837.P8047744370832424875

namespace A008837

/-- `record[∏{p}[2*n+1, C(#, 2)]]` -/
def P8047744370832424875.Spec : Prop :=
  ∀ n, (P8047744370832424875.a n : ℤ) = A008837 (n + 1)

end A008837

/-!
# A008838: a(n) = floor(n/8)*ceiling(n/8).

The programs for A008838, the canonical program `A008838.P11497290807893448015` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008838 has offset 0).

The definition of A008838 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n/8)*ceil(n/8)` (program `A008838.P11497290807893448015`, by `A008838.P11497290807893448015.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008838.P11497290807893448015

`floor(n/8)*ceil(n/8)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008838

/-- `floor(n/8)*ceil(n/8)` -/
def P11497290807893448015.Spec : Prop :=
  ∀ n, P11497290807893448015.a n = A008838 n

theorem P11497290807893448015.correct : P11497290807893448015.Spec := by
  intro n
  simp only [A008838]

end A008838

/-! ## A008838.P11696227518203194093

`ogf((x^8-x^10)/(1-2x+x^2-2x^8+4x^9-2x^10+x^16-2x^17+x^18))`
-/

namespace A008838.P11696227518203194093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1] [1, -2, 1, 0, 0, 0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, 1, -2, 1] n

end

end A008838.P11696227518203194093

namespace A008838

/-- `ogf((x^8-x^10)/(1-2x+x^2-2x^8+4x^9-2x^10+x^16-2x^17+x^18))` -/
def P11696227518203194093.Spec : Prop :=
  ∀ n, P11696227518203194093.a n = A008838 n

end A008838

/-! ## A008838.P5735933559588883883

`A008238(A004525(n))`
-/

namespace A008838.P5735933559588883883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008238 (A004525 n).toNat

end

end A008838.P5735933559588883883

namespace A008838

/-- `A008238(A004525(n))` -/
def P5735933559588883883.Spec : Prop :=
  ∀ n, P5735933559588883883.a n = A008838 n

end A008838

/-! ## A008838.P990312622875914595

`A008737(A330881(n))`
-/

namespace A008838.P990312622875914595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008737 (A330881 n).toNat

end

end A008838.P990312622875914595

namespace A008838

/-- `A008737(A330881(n))` -/
def P990312622875914595.Spec : Prop :=
  ∀ n, P990312622875914595.a n = A008838 n

end A008838

/-! ## A008838.P10635374933970203368

`A002620(or(A002265(n), A166486(n)))`
-/

namespace A008838.P10635374933970203368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (Int.lor (A002265 n) (A166486 n)).toNat

end

end A008838.P10635374933970203368

namespace A008838

/-- `A002620(or(A002265(n), A166486(n)))` -/
def P10635374933970203368.Spec : Prop :=
  ∀ n, P10635374933970203368.a n = A008838 n

end A008838

/-! ## A008838.P13845636344789047588

`A110656(n+1)*A110656(n)-A110656(n)`
-/

namespace A008838.P13845636344789047588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (n + 1) * A110656 n - A110656 n

end

end A008838.P13845636344789047588

namespace A008838

/-- `A110656(n+1)*A110656(n)-A110656(n)` -/
def P13845636344789047588.Spec : Prop :=
  ∀ n, P13845636344789047588.a n = A008838 n

end A008838

/-! ## A008838.P15115301300896977873

`A008857(A248375(n))`
-/

namespace A008838.P15115301300896977873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008857 (A248375 n).toNat

end

end A008838.P15115301300896977873

namespace A008838

/-- `A008857(A248375(n))` -/
def P15115301300896977873.Spec : Prop :=
  ∀ n, P15115301300896977873.a n = A008838 n

end A008838

/-! ## A008838.P2161900531828311818

`∑[A142150(A142150(A002265(2*n)))]`
-/

namespace A008838.P2161900531828311818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A142150 (A002265 (2 * n)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008838.P2161900531828311818

namespace A008838

/-- `∑[A142150(A142150(A002265(2*n)))]` -/
def P2161900531828311818.Spec : Prop :=
  ∀ n, P2161900531828311818.a n = A008838 n

end A008838

/-! ## A008838.P3150079130552045805

`A028391(A110656(n+1)*A110656(n))`
-/

namespace A008838.P3150079130552045805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028391 (A110656 (n + 1) * A110656 n).toNat

end

end A008838.P3150079130552045805

namespace A008838

/-- `A028391(A110656(n+1)*A110656(n))` -/
def P3150079130552045805.Spec : Prop :=
  ∀ n, P3150079130552045805.a n = A008838 n

end A008838

/-! ## A008838.P8258122444675731749

`A002265(or(A002265(n), A166486(n))²)`
-/

namespace A008838.P8258122444675731749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (Int.lor (A002265 n) (A166486 n) ^ 2).toNat

end

end A008838.P8258122444675731749

namespace A008838

/-- `A002265(or(A002265(n), A166486(n))²)` -/
def P8258122444675731749.Spec : Prop :=
  ∀ n, P8258122444675731749.a n = A008838 n

end A008838

/-!
# A008839: Numbers k such that the decimal expansion of 5^k contains no zeros.

The programs for A008839, there is no canonical definition to state claims against.
-/

/-! ## A008839.P1145141603223159478

`lt[0, ∏{digits}[5^n, #]]`
-/

namespace A008839.P1145141603223159478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).prod

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A008839.P1145141603223159478

/-! ## A008839.P10554576486182341973

`eq[0, A253638(n)]`
-/

namespace A008839.P10554576486182341973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253638 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A008839.P10554576486182341973

/-! ## A008839.P16511158384738493956

`val(A195948(n+1), 5)`
-/

namespace A008839.P16511158384738493956
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A195948 (n + 1)).toNat 5

end

end A008839.P16511158384738493956

/-!
# A008840: Number of monotone self-dual Boolean functions of n variables that are inequivalent under the symmetric group.

The programs for A008840, there is no canonical definition to state claims against.
-/

/-! ## A008840.P9592610045853712217

`A107765(n)+a(n-1)` with `a(0)=0`
-/

namespace A008840.P9592610045853712217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A107765 n + a (n - 1)

end

end A008840.P9592610045853712217

/-! ## A008840.P13056252081274777029

`∑[A107765(abs(1-n)+1)]`
-/

namespace A008840.P13056252081274777029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107765 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008840.P13056252081274777029

/-! ## A008840.P3885310731731755113

`∑[A107765(A028310(n))]-1`
-/

namespace A008840.P3885310731731755113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107765 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A008840.P3885310731731755113

/-! ## A008840.P6240510225930808432

`∑[A107765(n+1)]-A107765(n+1)`
-/

namespace A008840.P6240510225930808432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A107765 (n + 1)

end

end A008840.P6240510225930808432

/-!
# A008843: Squares of NSW numbers (A002315): x^2 such that x^2 - 2y^2 = -1 for some y.

The programs for A008843, the canonical program `A008843.P10618274077276836343` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008843 has offset 0).

The definition of A008843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008843.P18418059695336111396

`ogf((1+14x+x^2)/(1-35x+35x^2-x^3))`
-/

namespace A008843.P18418059695336111396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 14, 1] [1, -35, 35, -1] n

end

end A008843.P18418059695336111396

namespace A008843

/-- `ogf((1+14x+x^2)/(1-35x+35x^2-x^3))` -/
def P18418059695336111396.Spec : Prop :=
  ∀ n, P18418059695336111396.a n = A008843 n

/-- Found by the tactic `generating_function`. -/
theorem P18418059695336111396.correct : P18418059695336111396.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008843, Nat.add_sub_cancel, A008843.P18418059695336111396.a, A008843.P10618274077276836343.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008843

/-! ## A008843.P10618274077276836343

`34*a(n-1)-a(n-2)+16` with `a(0)=1, a(1)=49`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008843

/-- `34*a(n-1)-a(n-2)+16` -/
def P10618274077276836343.Spec : Prop :=
  ∀ n, P10618274077276836343.a n = A008843 n

theorem P10618274077276836343.correct : P10618274077276836343.Spec := by
  intro n
  simp only [A008843]

end A008843

/-! ## A008843.P9614945656866548167

`A002315(n)²`
-/

namespace A008843.P9614945656866548167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n ^ 2

end

end A008843.P9614945656866548167

namespace A008843

/-- `A002315(n)²` -/
def P9614945656866548167.Spec : Prop :=
  ∀ n, P9614945656866548167.a n = A008843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9614945656866548167.correct : P9614945656866548167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008843] [A008843.P9614945656866548167.a, A008843.P10618274077276836343.a] [A002315, A002315.P5084403563182278193.a]

end A008843

/-! ## A008843.P13984342790132259379

`A001108(2*n+1)`
-/

namespace A008843.P13984342790132259379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001108 (2 * n + 1)

end

end A008843.P13984342790132259379

namespace A008843

/-- `A001108(2*n+1)` -/
def P13984342790132259379.Spec : Prop :=
  ∀ n, P13984342790132259379.a n = A008843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13984342790132259379.correct : P13984342790132259379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008843] [A008843.P13984342790132259379.a, A008843.P10618274077276836343.a] [A001108, A001108.P10275645002028030722.a]

end A008843

/-! ## A008843.P12627928305311435138

`2*A008844(n)-1`
-/

namespace A008843.P12627928305311435138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008844 n - 1

end

end A008843.P12627928305311435138

namespace A008843

/-- `2*A008844(n)-1` -/
def P12627928305311435138.Spec : Prop :=
  ∀ n, P12627928305311435138.a n = A008843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12627928305311435138.correct : P12627928305311435138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008843] [A008843.P12627928305311435138.a, A008843.P10618274077276836343.a] [A008844, A008844.P17120387419384741438.a]

end A008843

/-! ## A008843.P6451536576592444040

`floor(A046176(n+1)*sqrt(2))`
-/

namespace A008843.P6451536576592444040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046176 (n + 1) : ℝ) * Real.sqrt (2 : ℝ)⌋

end

end A008843.P6451536576592444040

namespace A008843

/-- `floor(A046176(n+1)*sqrt(2))` -/
def P6451536576592444040.Spec : Prop :=
  ∀ n, P6451536576592444040.a n = A008843 n

end A008843

/-! ## A008843.P10111929314685571020

`∑{#}[4*n+1, A000129(#)]`
-/

namespace A008843.P10111929314685571020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000129 k

end

end A008843.P10111929314685571020

namespace A008843

/-- `∑{#}[4*n+1, A000129(#)]` -/
def P10111929314685571020.Spec : Prop :=
  ∀ n, P10111929314685571020.a n = A008843 n

end A008843

/-! ## A008843.P14357069182525616538

`2*A001653(n+1)²-1`
-/

namespace A008843.P14357069182525616538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001653 (n + 1) ^ 2 - 1

end

end A008843.P14357069182525616538

namespace A008843

/-- `2*A001653(n+1)²-1` -/
def P14357069182525616538.Spec : Prop :=
  ∀ n, P14357069182525616538.a n = A008843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14357069182525616538.correct : P14357069182525616538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008843] [A008843.P14357069182525616538.a, A008843.P10618274077276836343.a] [A001653, A001653.P8010489916102110827.a]

end A008843

/-! ## A008843.P13260188027746540906

`ceil(∑[((sqrt(2)+1)^n)²])²`
-/

namespace A008843.P13260188027746540906
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (2 : ℝ) + 1) ^ n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ ^ 2

end

end A008843.P13260188027746540906

namespace A008843

/-- `ceil(∑[((sqrt(2)+1)^n)²])²` -/
def P13260188027746540906.Spec : Prop :=
  ∀ n, P13260188027746540906.a n = A008843 n

end A008843

/-! ## A008843.P18384836011615228773

`A008845(n)+1`
-/

namespace A008843.P18384836011615228773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008845 n + 1

end

end A008843.P18384836011615228773

namespace A008843

/-- `A008845(n)+1` -/
def P18384836011615228773.Spec : Prop :=
  ∀ n, P18384836011615228773.a n = A008843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18384836011615228773.correct : P18384836011615228773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008843] [A008843.P18384836011615228773.a, A008843.P10618274077276836343.a] [A008845, A008845.P7229232313566230322.a]

end A008843

/-!
# A008844: Squares of sequence A001653: y^2 such that x^2 - 2*y^2 = -1 for some x.

The programs for A008844, the canonical program `A008844.P17120387419384741438` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008844 has offset 0).

The definition of A008844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008844.P8115241993476634895

`ogf((1-10x+x^2)/(1-35x+35x^2-x^3))`
-/

namespace A008844.P8115241993476634895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10, 1] [1, -35, 35, -1] n

end

end A008844.P8115241993476634895

namespace A008844

/-- `ogf((1-10x+x^2)/(1-35x+35x^2-x^3))` -/
def P8115241993476634895.Spec : Prop :=
  ∀ n, P8115241993476634895.a n = A008844 n

/-- Found by the tactic `generating_function`. -/
theorem P8115241993476634895.correct : P8115241993476634895.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008844, Nat.add_sub_cancel, A008844.P8115241993476634895.a, A008844.P17120387419384741438.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008844

/-! ## A008844.P17120387419384741438

`34*a(n-1)-a(n-2)-8` with `a(0)=1, a(1)=25`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008844

/-- `34*a(n-1)-a(n-2)-8` -/
def P17120387419384741438.Spec : Prop :=
  ∀ n, P17120387419384741438.a n = A008844 n

theorem P17120387419384741438.correct : P17120387419384741438.Spec := by
  intro n
  simp only [A008844]

end A008844

/-! ## A008844.P12043338105750699302

`A078522(n+1)+1`
-/

namespace A008844.P12043338105750699302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078522 (n + 1) + 1

end

end A008844.P12043338105750699302

namespace A008844

/-- `A078522(n+1)+1` -/
def P12043338105750699302.Spec : Prop :=
  ∀ n, P12043338105750699302.a n = A008844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12043338105750699302.correct : P12043338105750699302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008844] [A008844.P12043338105750699302.a, A008844.P17120387419384741438.a] [A078522, A078522.P18325188573431788692.a]

end A008844

/-! ## A008844.P12792914842714652413

`ceil(A046176(n+1)/sqrt(2))`
-/

namespace A008844.P12792914842714652413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A046176 (n + 1) : ℝ) / Real.sqrt (2 : ℝ)⌉

end

end A008844.P12792914842714652413

namespace A008844

/-- `ceil(A046176(n+1)/sqrt(2))` -/
def P12792914842714652413.Spec : Prop :=
  ∀ n, P12792914842714652413.a n = A008844 n

end A008844

/-! ## A008844.P18118240570605635679

`A001652(n)²+A046090(n)²`
-/

namespace A008844.P18118240570605635679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001652 n ^ 2 + A046090 n ^ 2

end

end A008844.P18118240570605635679

namespace A008844

/-- `A001652(n)²+A046090(n)²` -/
def P18118240570605635679.Spec : Prop :=
  ∀ n, P18118240570605635679.a n = A008844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18118240570605635679.correct : P18118240570605635679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008844] [A008844.P18118240570605635679.a, A008844.P17120387419384741438.a] [A001652, A001652.P6132989287930925608.a, A046090, A046090.P5392901098654976716.a]

end A008844

/-! ## A008844.P5952067770866900073

`1/8*((1+sqrt(2))^(4*n+2)+(1-sqrt(2))^(4*n+2)+2)`
-/

namespace A008844.P5952067770866900073
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 8 : ℝ) * ((1 + Real.sqrt (2 : ℝ)) ^ (4 * n + 2) + (1 - Real.sqrt (2 : ℝ)) ^ (4 * n + 2) + 2)

end

end A008844.P5952067770866900073

namespace A008844

/-- `1/8*((1+sqrt(2))^(4*n+2)+(1-sqrt(2))^(4*n+2)+2)` -/
def P5952067770866900073.Spec : Prop :=
  ∀ n, P5952067770866900073.a n = (A008844 n : ℝ)

end A008844

/-! ## A008844.P17750513614918749615

`record[1-floor(a(n-1)/(3-sqrt(8)))]` with `a(0)=1`
-/

namespace A008844.P17750513614918749615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - ⌊(f1 (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008844.P17750513614918749615

namespace A008844

/-- `record[1-floor(a(n-1)/(3-sqrt(8)))]` -/
def P17750513614918749615.Spec : Prop :=
  ∀ n, P17750513614918749615.a n = A008844 n

end A008844

/-! ## A008844.P4330106974157354779

`record[-floor((sqrt(2)+1)*a(n-1))]²` with `a(0)=1`
-/

namespace A008844.P4330106974157354779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -⌊(Real.sqrt (2 : ℝ) + 1) * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A008844.P4330106974157354779

namespace A008844

/-- `record[-floor((sqrt(2)+1)*a(n-1))]²` -/
def P4330106974157354779.Spec : Prop :=
  ∀ n, P4330106974157354779.a n = A008844 n

end A008844

/-! ## A008844.P12617552249372815404

`record[a(n-2)-a(n-1)-a(n-1)]²` with `a(0)=1, a(1)=0`
-/

namespace A008844.P12617552249372815404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A008844.P12617552249372815404

namespace A008844

/-- `record[a(n-2)-a(n-1)-a(n-1)]²` -/
def P12617552249372815404.Spec : Prop :=
  ∀ n, P12617552249372815404.a n = A008844 n

end A008844

/-! ## A008844.P380718332215951853

`A089928(4*n)`
-/

namespace A008844.P380718332215951853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089928 (4 * n)

end

end A008844.P380718332215951853

namespace A008844

/-- `A089928(4*n)` -/
def P380718332215951853.Spec : Prop :=
  ∀ n, P380718332215951853.a n = A008844 n

end A008844

/-!
# A008845: Numbers k such that k+1 and k/2+1 are squares.

The programs for A008845, the canonical program `A008845.P7229232313566230322` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008845 has offset 0).

The definition of A008845 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008845.P6182102522173914656

`ogf(48x/(1-35x+35x^2-x^3))`
-/

namespace A008845.P6182102522173914656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 48] [1, -35, 35, -1] n

end

end A008845.P6182102522173914656

namespace A008845

/-- `ogf(48x/(1-35x+35x^2-x^3))` -/
def P6182102522173914656.Spec : Prop :=
  ∀ n, P6182102522173914656.a n = A008845 n

/-- Found by the tactic `generating_function`. -/
theorem P6182102522173914656.correct : P6182102522173914656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008845, Nat.add_sub_cancel, A008845.P6182102522173914656.a, A008845.P7229232313566230322.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008845

/-! ## A008845.P7229232313566230322

`34*a(n-1)-a(n-2)+48` with `a(0)=0, a(1)=48`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008845

/-- `34*a(n-1)-a(n-2)+48` -/
def P7229232313566230322.Spec : Prop :=
  ∀ n, P7229232313566230322.a n = A008845 n

theorem P7229232313566230322.correct : P7229232313566230322.Spec := by
  intro n
  simp only [A008845]

end A008845

/-! ## A008845.P15526200815569867538

`16*A075528(n)`
-/

namespace A008845.P15526200815569867538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A075528 n

end

end A008845.P15526200815569867538

namespace A008845

/-- `16*A075528(n)` -/
def P15526200815569867538.Spec : Prop :=
  ∀ n, P15526200815569867538.a n = A008845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15526200815569867538.correct : P15526200815569867538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008845] [A008845.P15526200815569867538.a, A008845.P7229232313566230322.a] [A075528, A075528.P17696167381433019680.a]

end A008845

/-! ## A008845.P9477910334701714975

`2*(A008844(n)-1)`
-/

namespace A008845.P9477910334701714975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008844 n - 1)

end

end A008845.P9477910334701714975

namespace A008845

/-- `2*(A008844(n)-1)` -/
def P9477910334701714975.Spec : Prop :=
  ∀ n, P9477910334701714975.a n = A008845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9477910334701714975.correct : P9477910334701714975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008845] [A008845.P9477910334701714975.a, A008845.P7229232313566230322.a] [A008844, A008844.P17120387419384741438.a]

end A008845

/-! ## A008845.P1195459783839629999

`ceil(∑[((sqrt(2)+1)^n)²])²-1`
-/

namespace A008845.P1195459783839629999
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (2 : ℝ) + 1) ^ n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ ^ 2 - 1

end

end A008845.P1195459783839629999

namespace A008845

/-- `ceil(∑[((sqrt(2)+1)^n)²])²-1` -/
def P1195459783839629999.Spec : Prop :=
  ∀ n, P1195459783839629999.a n = A008845 n

end A008845

/-! ## A008845.P18390281825457972426

`xor(1, ceil(∑[((sqrt(2)+1)^n)²])²)`
-/

namespace A008845.P18390281825457972426
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (2 : ℝ) + 1) ^ n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ ^ 2)

end

end A008845.P18390281825457972426

namespace A008845

/-- `xor(1, ceil(∑[((sqrt(2)+1)^n)²])²)` -/
def P18390281825457972426.Spec : Prop :=
  ∀ n, P18390281825457972426.a n = A008845 n

end A008845

/-! ## A008845.P16595837965743539938

`6*∑[34*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=8`
-/

namespace A008845.P16595837965743539938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 8] fun n f1 =>
  34 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A008845.P16595837965743539938

namespace A008845

/-- `6*∑[34*a(n-1)-a(n-2)]` -/
def P16595837965743539938.Spec : Prop :=
  ∀ n, P16595837965743539938.a n = A008845 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16595837965743539938.correct : P16595837965743539938.Spec := by
  sequence_tactic Tactics.keepers_merged [A008845] [A008845.P16595837965743539938.f1, A008845.P16595837965743539938.a, A008845.P7229232313566230322.a] []

end A008845

/-! ## A008845.P3791405169735023096

`4*A098602(n)`
-/

namespace A008845.P3791405169735023096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A098602 n

end

end A008845.P3791405169735023096

namespace A008845

/-- `4*A098602(n)` -/
def P3791405169735023096.Spec : Prop :=
  ∀ n, P3791405169735023096.a n = A008845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3791405169735023096.correct : P3791405169735023096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008845] [A008845.P3791405169735023096.a, A008845.P7229232313566230322.a] [A098602, A098602.P1906301657447036642.a, A001652, A001652.P6132989287930925608.a, A046090, A046090.P5392901098654976716.a]

end A008845

/-! ## A008845.P1529288674421404412

`8*A029549(n)`
-/

namespace A008845.P1529288674421404412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A029549 n

end

end A008845.P1529288674421404412

namespace A008845

/-- `8*A029549(n)` -/
def P1529288674421404412.Spec : Prop :=
  ∀ n, P1529288674421404412.a n = A008845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1529288674421404412.correct : P1529288674421404412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008845] [A008845.P1529288674421404412.a, A008845.P7229232313566230322.a] [A029549, A029549.P2226111609078348210.a, A001109, A001109.P14455961844001046772.a]

end A008845

/-! ## A008845.P1715051506979933267

`∑[A081554(2*n)]`
-/

namespace A008845.P1715051506979933267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081554 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008845.P1715051506979933267

namespace A008845

/-- `∑[A081554(2*n)]` -/
def P1715051506979933267.Spec : Prop :=
  ∀ n, P1715051506979933267.a n = A008845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1715051506979933267.correct : P1715051506979933267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008845] [A008845.P1715051506979933267.f1, A008845.P1715051506979933267.a, A008845.P7229232313566230322.a] [A081554, A081554.P7660695786809032518.a]

end A008845

/-!
# A008846: Hypotenuses of primitive Pythagorean triangles.

The programs for A008846, the canonical program `A008846.P8671149939260561417` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008846 has offset 1).

The definition of A008846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6594 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008846.P16956327949586748216

`sqrt(A360280(1+n))`
-/

namespace A008846.P16956327949586748216
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A360280 (1 + n) : ℝ)

end

end A008846.P16956327949586748216

namespace A008846

/-- `sqrt(A360280(1+n))` -/
def P16956327949586748216.Spec : Prop :=
  ∀ n, P16956327949586748216.a n = (A008846 (n + 1) : ℝ)

end A008846

/-! ## A008846.P18104394523940027432

`A157075(1+n)/2`
-/

namespace A008846.P18104394523940027432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157075 (1 + n) : ℚ) / 2

end

end A008846.P18104394523940027432

namespace A008846

/-- `A157075(1+n)/2` -/
def P18104394523940027432.Spec : Prop :=
  ∀ n, P18104394523940027432.a n = (A008846 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18104394523940027432.correct : P18104394523940027432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008846] [A008846.P18104394523940027432.a, A008846.P8671149939260561417.f1, A008846.P8671149939260561417.a] [A008784, A008784.P11903729417169927821.f1, A008784.P11903729417169927821.a, A157075, A157075.P6307101692987451821.a, A187074, A187074.P1071357817363202519.a, A072437, A072437.P9080563627844174689.f1, A072437.P9080563627844174689.f2, A072437.P9080563627844174689.a, A098725, A098725.P3697398069099776754.a, A140211, A140211.P16537942396198288479.f1, A140211.P16537942396198288479.a, A028310, A028310.P18130301328277559831.a, A062828, A062828.P6719252676437091402.a]

end A008846

/-! ## A008846.P2799355496288576111

`1+4*A094178(n+1)`
-/

namespace A008846.P2799355496288576111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 4 * A094178 (n + 1)

end

end A008846.P2799355496288576111

namespace A008846

/-- `1+4*A094178(n+1)` -/
def P2799355496288576111.Spec : Prop :=
  ∀ n, P2799355496288576111.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P16501539196220995294

`A360280(n+1)^(1/2)`
-/

namespace A008846.P16501539196220995294
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A360280 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A008846.P16501539196220995294

namespace A008846

/-- `A360280(n+1)^(1/2)` -/
def P16501539196220995294.Spec : Prop :=
  ∀ n, P16501539196220995294.a n = (A008846 (n + 1) : ℝ)

end A008846

/-! ## A008846.P9982322411558995331

`A141614(n)+a(n-1)` with `a(0)=5`
-/

namespace A008846.P9982322411558995331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A141614 n + a (n - 1)

end

end A008846.P9982322411558995331

namespace A008846

/-- `A141614(n)+a(n-1)` -/
def P9982322411558995331.Spec : Prop :=
  ∀ n, P9982322411558995331.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P14891052524074110621

`A360280(n+1)%A157075(n+1)`
-/

namespace A008846.P14891052524074110621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A360280 (n + 1)) (A157075 (n + 1))

end

end A008846.P14891052524074110621

namespace A008846

/-- `A360280(n+1)%A157075(n+1)` -/
def P14891052524074110621.Spec : Prop :=
  ∀ n, P14891052524074110621.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P17706455190692835231

`A004613(2+n)`
-/

namespace A008846.P17706455190692835231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004613 (2 + n)

end

end A008846.P17706455190692835231

namespace A008846

/-- `A004613(2+n)` -/
def P17706455190692835231.Spec : Prop :=
  ∀ n, P17706455190692835231.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P8801800496328582617

`∩[2*n+1, A008784(n+2)]`
-/

namespace A008846.P8801800496328582617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008846.P8801800496328582617

namespace A008846

/-- `∩[2*n+1, A008784(n+2)]` -/
def P8801800496328582617.Spec : Prop :=
  ∀ n, (P8801800496328582617.a n : ℤ) = A008846 (n + 1)

end A008846

/-! ## A008846.P11983609202099622974

`filter[A008784(n+1), A355450(#)]`
-/

namespace A008846.P11983609202099622974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355450 (f1 j).toNat = 1) n)

end

end A008846.P11983609202099622974

namespace A008846

/-- `filter[A008784(n+1), A355450(#)]` -/
def P11983609202099622974.Spec : Prop :=
  ∀ n, P11983609202099622974.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P8671149939260561417

`filter[A008784(n+2), A187074(#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A008846

/-- `filter[A008784(n+2), A187074(#)]` -/
def P8671149939260561417.Spec : Prop :=
  ∀ n, P8671149939260561417.a n = A008846 (n + 1)

theorem P8671149939260561417.correct : P8671149939260561417.Spec := by
  intro n
  simp only [A008846, Nat.add_sub_cancel]

end A008846

/-! ## A008846.P15250776499018583442

`filter[A008784(n+2), A093719(#)]`
-/

namespace A008846.P15250776499018583442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A008846.P15250776499018583442

namespace A008846

/-- `filter[A008784(n+2), A093719(#)]` -/
def P15250776499018583442.Spec : Prop :=
  ∀ n, P15250776499018583442.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P14871745819978450358

`filter[A008784(n+2), A152822(#)]`
-/

namespace A008846.P14871745819978450358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A008846.P14871745819978450358

namespace A008846

/-- `filter[A008784(n+2), A152822(#)]` -/
def P14871745819978450358.Spec : Prop :=
  ∀ n, P14871745819978450358.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P456147578010318823

`filter[A008784(n+2), A320106(#)]`
-/

namespace A008846.P456147578010318823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320106 (f1 j).toNat = 1) n)

end

end A008846.P456147578010318823

namespace A008846

/-- `filter[A008784(n+2), A320106(#)]` -/
def P456147578010318823.Spec : Prop :=
  ∀ n, P456147578010318823.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P7742157964687941094

`filter[A008784(n+2), A035263(#)]`
-/

namespace A008846.P7742157964687941094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A008846.P7742157964687941094

namespace A008846

/-- `filter[A008784(n+2), A035263(#)]` -/
def P7742157964687941094.Spec : Prop :=
  ∀ n, P7742157964687941094.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P18383626512889233388

`record[A020882(n+1)%A020882(n+2)]`
-/

namespace A008846.P18383626512889233388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020882 (n + 1)) (A020882 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008846.P18383626512889233388

namespace A008846

/-- `record[A020882(n+1)%A020882(n+2)]` -/
def P18383626512889233388.Spec : Prop :=
  ∀ n, P18383626512889233388.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P591823275411021702

`∩[2*n+1, A057129(n+2)]`
-/

namespace A008846.P591823275411021702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057129 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008846.P591823275411021702

namespace A008846

/-- `∩[2*n+1, A057129(n+2)]` -/
def P591823275411021702.Spec : Prop :=
  ∀ n, (P591823275411021702.a n : ℤ) = A008846 (n + 1)

end A008846

/-! ## A008846.P14560582784350720326

`filter[A057129(n+1), A355450(#)]`
-/

namespace A008846.P14560582784350720326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355450 (f1 j).toNat = 1) n)

end

end A008846.P14560582784350720326

namespace A008846

/-- `filter[A057129(n+1), A355450(#)]` -/
def P14560582784350720326.Spec : Prop :=
  ∀ n, P14560582784350720326.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P6709523480233709183

`filter[A057129(n+2), A093719(#)]`
-/

namespace A008846.P6709523480233709183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057129 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A008846.P6709523480233709183

namespace A008846

/-- `filter[A057129(n+2), A093719(#)]` -/
def P6709523480233709183.Spec : Prop :=
  ∀ n, P6709523480233709183.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P16836323405639939096

`filter[A057129(n+2), A320106(#)]`
-/

namespace A008846.P16836323405639939096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057129 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320106 (f1 j).toNat = 1) n)

end

end A008846.P16836323405639939096

namespace A008846

/-- `filter[A057129(n+2), A320106(#)]` -/
def P16836323405639939096.Spec : Prop :=
  ∀ n, P16836323405639939096.a n = A008846 (n + 1)

end A008846

/-! ## A008846.P10171625558878534296

`filter[A057129(n+2), A354354(#)]`
-/

namespace A008846.P10171625558878534296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057129 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A008846.P10171625558878534296

namespace A008846

/-- `filter[A057129(n+2), A354354(#)]` -/
def P10171625558878534296.Spec : Prop :=
  ∀ n, P10171625558878534296.a n = A008846 (n + 1)

end A008846

/-!
# A008847: Numbers k such that sum of divisors of k^2 is a square.

The programs for A008847, there is no canonical definition to state claims against.
-/

/-! ## A008847.P9010827971708322537

`sqrt(A008848(n+1))`
-/

namespace A008847.P9010827971708322537
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008848 (n + 1) : ℝ)

end

end A008847.P9010827971708322537

/-! ## A008847.P1869760268622755387

`A008848(n+1)^(A054977(n)/2)`
-/

namespace A008847.P1869760268622755387
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A008848 (n + 1) : ℝ) ^ ((A054977 n : ℚ) / 2 : ℝ)

end

end A008847.P1869760268622755387

/-! ## A008847.P15613787759213920229

`root(A008848(n+1), A071188(A071188(n+1)))`
-/

namespace A008847.P15613787759213920229
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A008848 (n + 1) : ℝ) ^ (1 / (A071188 (A071188 (n + 1)).toNat : ℝ))

end

end A008847.P15613787759213920229

/-! ## A008847.P16544713017411890588

`A008848(n+1)^(A005843(n)/A008574(n))`
-/

namespace A008847.P16544713017411890588
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A008848 (n + 1) : ℝ) ^ ((A005843 n : ℚ) / (A008574 n : ℚ) : ℝ)

end

end A008847.P16544713017411890588

/-!
# A008848: Squares whose sum of divisors is a square.

The programs for A008848, there is no canonical definition to state claims against.
-/

/-! ## A008848.P17318902947130472434

`A008847(n+1)²`
-/

namespace A008848.P17318902947130472434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008847 (n + 1) ^ 2

end

end A008848.P17318902947130472434

/-! ## A008848.P13905004118882257988

`A008847(1+n)^2`
-/

namespace A008848.P13905004118882257988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008847 (1 + n) ^ 2

end

end A008848.P13905004118882257988

/-! ## A008848.P8201144844733204876

`A008847(1+n)*A008847(n+1)`
-/

namespace A008848.P8201144844733204876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008847 (1 + n) * A008847 (n + 1)

end

end A008848.P8201144844733204876

/-! ## A008848.P11743249471464361650

`∩[A097025(n+1), A128607(n+1)]`
-/

namespace A008848.P11743249471464361650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128607 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008848.P11743249471464361650

/-! ## A008848.P4236342883530879654

`∩[A069070(n+1), A097025(n+1)]`
-/

namespace A008848.P4236342883530879654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069070 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008848.P4236342883530879654

/-!
# A008851: Congruent to 0 or 1 mod 5.

The programs for A008851, the canonical program `A008851.P13943248388909222760` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008851 has offset 1).

The definition of A008851 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008851.P13943248388909222760

`a(n-2)+5` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008851

/-- `a(n-2)+5` -/
def P13943248388909222760.Spec : Prop :=
  ∀ n, (P13943248388909222760.a n : ℤ) = A008851 (n + 1)

theorem P13943248388909222760.correct : P13943248388909222760.Spec := by
  intro n
  simp only [A008851, Nat.add_sub_cancel]

end A008851

/-! ## A008851.P4732500749738656939

`ogf((x+4x^2)/(1-x-x^2+x^3))`
-/

namespace A008851.P4732500749738656939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4] [1, -1, -1, 1] n

end

end A008851.P4732500749738656939

namespace A008851

/-- `ogf((x+4x^2)/(1-x-x^2+x^3))` -/
def P4732500749738656939.Spec : Prop :=
  ∀ n, P4732500749738656939.a n = A008851 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4732500749738656939.correct : P4732500749738656939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008851, Nat.add_sub_cancel, A008851.P4732500749738656939.a, A008851.P13943248388909222760.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A008851

/-! ## A008851.P6507271523140796939

`floor(5/3*floor(3*n/2))`
-/

namespace A008851.P6507271523140796939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 : ℚ) / 3 * (⌊(3 * n : ℚ) / 2⌋ : ℚ)⌋

end

end A008851.P6507271523140796939

namespace A008851

/-- `floor(5/3*floor(3*n/2))` -/
def P6507271523140796939.Spec : Prop :=
  ∀ n, P6507271523140796939.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P2624106422536088932

`∑[gcd(2, n)²]-4`
-/

namespace A008851.P2624106422536088932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A008851.P2624106422536088932

namespace A008851

/-- `∑[gcd(2, n)²]-4` -/
def P2624106422536088932.Spec : Prop :=
  ∀ n, P2624106422536088932.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P8765362473054073990

`record[n/(n%5)!]`
-/

namespace A008851.P8765362473054073990
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial (n % 5) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008851.P8765362473054073990

namespace A008851

/-- `record[n/(n%5)!]` -/
def P8765362473054073990.Spec : Prop :=
  ∀ n, P8765362473054073990.a n = (A008851 (n + 1) : ℚ)

end A008851

/-! ## A008851.P12578210255605615150

`∑[gcd(4, n^3)]-4`
-/

namespace A008851.P12578210255605615150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 (n ^ 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A008851.P12578210255605615150

namespace A008851

/-- `∑[gcd(4, n^3)]-4` -/
def P12578210255605615150.Spec : Prop :=
  ∀ n, P12578210255605615150.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P707762624066532843

`∑[C(4, a(n-1))]` with `a(0)=0`
-/

namespace A008851.P707762624066532843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.choose 4 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P707762624066532843

namespace A008851

/-- `∑[C(4, a(n-1))]` -/
def P707762624066532843.Spec : Prop :=
  ∀ n, (P707762624066532843.a n : ℤ) = A008851 (n + 1)

end A008851

/-! ## A008851.P11048220902536791643

`∑[∑{p}[3*n, C(3, #)]]`
-/

namespace A008851.P11048220902536791643
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose 3 p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P11048220902536791643

namespace A008851

/-- `∑[∑{p}[3*n, C(3, #)]]` -/
def P11048220902536791643.Spec : Prop :=
  ∀ n, (P11048220902536791643.a n : ℤ) = A008851 (n + 1)

end A008851

/-! ## A008851.P12105263511807255883

`∑[∑{d}[n, round(1/#)]²]`
-/

namespace A008851.P12105263511807255883
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f2 n), SequenceMachineLib.roundAway (1 / (d : ℚ))) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P12105263511807255883

namespace A008851

/-- `∑[∑{d}[n, round(1/#)]²]` -/
def P12105263511807255883.Spec : Prop :=
  ∀ n, P12105263511807255883.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P2105340025815190895

`∑[5-a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A008851.P2105340025815190895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  5 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P2105340025815190895

namespace A008851

/-- `∑[5-a(n-1)]` -/
def P2105340025815190895.Spec : Prop :=
  ∀ n, P2105340025815190895.a n = A008851 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2105340025815190895.correct : P2105340025815190895.Spec := by
  sequence_tactic Tactics.keepers_merged [A008851] [A008851.P2105340025815190895.f1, A008851.P2105340025815190895.a, A008851.P13943248388909222760.a] []

end A008851

/-! ## A008851.P8084569252329107675

`∑[((n-1)%2+1)²]`
-/

namespace A008851.P8084569252329107675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod ((n : ℤ) - 1) 2 + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P8084569252329107675

namespace A008851

/-- `∑[((n-1)%2+1)²]` -/
def P8084569252329107675.Spec : Prop :=
  ∀ n, P8084569252329107675.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P10419463429262744198

`∑[(1-(1-n)%2)²]`
-/

namespace A008851.P10419463429262744198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - Int.tmod (1 - (n : ℤ)) 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P10419463429262744198

namespace A008851

/-- `∑[(1-(1-n)%2)²]` -/
def P10419463429262744198.Spec : Prop :=
  ∀ n, P10419463429262744198.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P8995942712489689269

`∑[gcd(n², 4%(n+2))]`
-/

namespace A008851.P8995942712489689269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n ^ 2) (4 % (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P8995942712489689269

namespace A008851

/-- `∑[gcd(n², 4%(n+2))]` -/
def P8995942712489689269.Spec : Prop :=
  ∀ n, (P8995942712489689269.a n : ℤ) = A008851 (n + 1)

end A008851

/-! ## A008851.P61313271811996903

`(record[and(n, -7)]+n)/2`
-/

namespace A008851.P61313271811996903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-7)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ) : ℚ) / 2

end

end A008851.P61313271811996903

namespace A008851

/-- `(record[and(n, -7)]+n)/2` -/
def P61313271811996903.Spec : Prop :=
  ∀ n, P61313271811996903.a n = (A008851 (n + 1) : ℚ)

end A008851

/-! ## A008851.P7865078380344311884

`∑[∑[ogf((x+4x^2)/(1+x))]]`
-/

namespace A008851.P7865078380344311884
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P7865078380344311884

namespace A008851

/-- `∑[∑[ogf((x+4x^2)/(1+x))]]` -/
def P7865078380344311884.Spec : Prop :=
  ∀ n, P7865078380344311884.a n = A008851 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7865078380344311884.correct : P7865078380344311884.Spec := by
  sequence_tactic Tactics.keepers_merged [A008851] [A008851.P7865078380344311884.f2, A008851.P7865078380344311884.f1, A008851.P7865078380344311884.a, A008851.P13943248388909222760.a] []

end A008851

/-! ## A008851.P8700296363814011119

`∑[4^a(∑[(-1)^n])]` with `a(0)=0`
-/

namespace A008851.P8700296363814011119
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  4 ^ f1 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P8700296363814011119

namespace A008851

/-- `∑[4^a(∑[(-1)^n])]` -/
def P8700296363814011119.Spec : Prop :=
  ∀ n, (P8700296363814011119.a n : ℤ) = A008851 (n + 1)

end A008851

/-! ## A008851.P2552239853560541585

`∑[(n^4-1)%4+1]`
-/

namespace A008851.P2552239853560541585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n ^ 4 : ℤ) - 1) 4 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P2552239853560541585

namespace A008851

/-- `∑[(n^4-1)%4+1]` -/
def P2552239853560541585.Spec : Prop :=
  ∀ n, P2552239853560541585.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P2094278441777625430

`∑[1-(1-n^4)%4]`
-/

namespace A008851.P2094278441777625430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (1 - (n ^ 4 : ℤ)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P2094278441777625430

namespace A008851

/-- `∑[1-(1-n^4)%4]` -/
def P2094278441777625430.Spec : Prop :=
  ∀ n, P2094278441777625430.a n = A008851 (n + 1)

end A008851

/-! ## A008851.P18155756729559489531

`lt[0, val((n+2)²+1, 5)]`
-/

namespace A008851.P18155756729559489531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 2) ^ 2 + 1) 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A008851.P18155756729559489531

namespace A008851

/-- `lt[0, val((n+2)²+1, 5)]` -/
def P18155756729559489531.Spec : Prop :=
  ∀ n, (P18155756729559489531.a n : ℤ) = A008851 (n + 1)

end A008851

/-! ## A008851.P14090336256553563589

`∑[(comp[3*(n+1)]%3)²]`
-/

namespace A008851.P14090336256553563589
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n % 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008851.P14090336256553563589

namespace A008851

/-- `∑[(comp[3*(n+1)]%3)²]` -/
def P14090336256553563589.Spec : Prop :=
  ∀ n, (P14090336256553563589.a n : ℤ) = A008851 (n + 1)

end A008851

/-!
# A008852: Numbers n such that n^2 and n have same last 2 digits.

The programs for A008852, the canonical program `A008852.P17275598693581520486` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008852 has offset 1).

The definition of A008852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008852.P12490073348183181278

`ogf((x+24x^2+51x^3+24x^4)/(1-x-x^4+x^5))`
-/

namespace A008852.P12490073348183181278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 24, 51, 24] [1, -1, 0, 0, -1, 1] n

end

end A008852.P12490073348183181278

namespace A008852

/-- `ogf((x+24x^2+51x^3+24x^4)/(1-x-x^4+x^5))` -/
def P12490073348183181278.Spec : Prop :=
  ∀ n, P12490073348183181278.a n = A008852 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12490073348183181278.correct : P12490073348183181278.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008852, Nat.add_sub_cancel, A008852.P12490073348183181278.a, A008852.P17275598693581520486.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008852

/-! ## A008852.P17275598693581520486

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=25, a(3)=76, a(4)=100`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008852

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P17275598693581520486.Spec : Prop :=
  ∀ n, P17275598693581520486.a n = A008852 (n + 1)

theorem P17275598693581520486.correct : P17275598693581520486.Spec := by
  intro n
  simp only [A008852, Nat.add_sub_cancel]

end A008852

/-! ## A008852.P13342201253655024890

`A008856(A028836(1+n))`
-/

namespace A008852.P13342201253655024890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008856 (A028836 (1 + n)).toNat

end

end A008852.P13342201253655024890

namespace A008852

/-- `A008856(A028836(1+n))` -/
def P13342201253655024890.Spec : Prop :=
  ∀ n, P13342201253655024890.a n = A008852 (n + 1)

end A008852

/-! ## A008852.P16329206205658788138

`eq[a(n-1)%50+n, n+2]` with `a(0)=2`
-/

namespace A008852.P16329206205658788138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) % 50 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A008852.P16329206205658788138

namespace A008852

/-- `eq[a(n-1)%50+n, n+2]` -/
def P16329206205658788138.Spec : Prop :=
  ∀ n, (P16329206205658788138.a n : ℤ) = A008852 (n + 1)

end A008852

/-! ## A008852.P9231822683520954253

`∩[A008856(n+1), A151980(n+1)]`
-/

namespace A008852.P9231822683520954253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008856 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008852.P9231822683520954253

namespace A008852

/-- `∩[A008856(n+1), A151980(n+1)]` -/
def P9231822683520954253.Spec : Prop :=
  ∀ n, (P9231822683520954253.a n : ℤ) = A008852 (n + 1)

end A008852

/-! ## A008852.P7952218688844178668

`eq[lcm(50, A161680(n)), A161680(n)]`
-/

namespace A008852.P7952218688844178668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 50 (A161680 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A008852.P7952218688844178668

namespace A008852

/-- `eq[lcm(50, A161680(n)), A161680(n)]` -/
def P7952218688844178668.Spec : Prop :=
  ∀ n, (P7952218688844178668.a n : ℤ) = A008852 (n + 1)

end A008852

/-! ## A008852.P732110151592375857

`A005408(A265424(n+3))-A265424(n+7)`
-/

namespace A008852.P732110151592375857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A265424 (n + 3)).toNat - A265424 (n + 7)

end

end A008852.P732110151592375857

namespace A008852

/-- `A005408(A265424(n+3))-A265424(n+7)` -/
def P732110151592375857.Spec : Prop :=
  ∀ n, P732110151592375857.a n = A008852 (n + 1)

end A008852

/-!
# A008853: Numbers k such that k^2 and k have same last 3 digits.

The programs for A008853, the canonical program `A008853.P12267259192730181730` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008853 has offset 1).

The definition of A008853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008853.P12937877517746102257

`ogf((x+375x^2+249x^3+375x^4)/(1-x-x^4+x^5))`
-/

namespace A008853.P12937877517746102257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 375, 249, 375] [1, -1, 0, 0, -1, 1] n

end

end A008853.P12937877517746102257

namespace A008853

/-- `ogf((x+375x^2+249x^3+375x^4)/(1-x-x^4+x^5))` -/
def P12937877517746102257.Spec : Prop :=
  ∀ n, P12937877517746102257.a n = A008853 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12937877517746102257.correct : P12937877517746102257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008853, Nat.add_sub_cancel, A008853.P12937877517746102257.a, A008853.P12267259192730181730.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008853

/-! ## A008853.P12267259192730181730

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=376, a(3)=625, a(4)=1000`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008853

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P12267259192730181730.Spec : Prop :=
  ∀ n, P12267259192730181730.a n = A008853 (n + 1)

theorem P12267259192730181730.correct : P12267259192730181730.Spec := by
  intro n
  simp only [A008853, Nat.add_sub_cancel]

end A008853

/-!
# A008854: Numbers that are congruent to {0, 1, 4} mod 5.

The programs for A008854, the canonical program `A008854.P2222206027881671294` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008854 has offset 1).

The definition of A008854 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A008854.anchor (n : ℕ) (hn : 1 ≤ n) : A008854 n = (Nat.nth (fun k => k % 5 ∈ ({0, 1, 4} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A008.A008854`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008854.P11040804218956885032

`ogf((x+3x^2+x^3)/(1-x-x^3+x^4))`
-/

namespace A008854.P11040804218956885032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 1] [1, -1, 0, -1, 1] n

end

end A008854.P11040804218956885032

namespace A008854

/-- `ogf((x+3x^2+x^3)/(1-x-x^3+x^4))` -/
def P11040804218956885032.Spec : Prop :=
  ∀ n, P11040804218956885032.a n = A008854 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11040804218956885032.correct : P11040804218956885032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008854, Nat.add_sub_cancel, A008854.P11040804218956885032.a, A008854.P2222206027881671294.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008854

/-! ## A008854.P2222206027881671294

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=5`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008854

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P2222206027881671294.Spec : Prop :=
  ∀ n, P2222206027881671294.a n = A008854 (n + 1)

theorem P2222206027881671294.correct : P2222206027881671294.Spec := by
  intro n
  simp only [A008854, Nat.add_sub_cancel]

end A008854

/-! ## A008854.P2360382985797846104

`5*(n+1)/3-2*(n+1)%3/3-1`
-/

namespace A008854.P2360382985797846104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) : ℚ) / 3 - ((2 * ((n + 1) % 3) : ℕ) : ℚ) / 3 - 1

end

end A008854.P2360382985797846104

namespace A008854

/-- `5*(n+1)/3-2*(n+1)%3/3-1` -/
def P2360382985797846104.Spec : Prop :=
  ∀ n, P2360382985797846104.a n = (A008854 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P2360382985797846104.correct : P2360382985797846104.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P2360382985797846104.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P1362192156947203086

`(15*(n+1)-15+6*cos(2*(n+1)*π/3)+2*sqrt(3)*sin(2*(n+1)*π/3))/9`
-/

namespace A008854.P1362192156947203086
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((15 * (n + 1) : ℤ) - 15 : ℝ) + 6 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) + 2 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9

end

end A008854.P1362192156947203086

namespace A008854

/-- `(15*(n+1)-15+6*cos(2*(n+1)*π/3)+2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
def P1362192156947203086.Spec : Prop :=
  ∀ n, P1362192156947203086.a n = (A008854 (n + 1) : ℝ)

end A008854

/-! ## A008854.P12664190420362899280

`A047217(n+2)-1`
-/

namespace A008854.P12664190420362899280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047217 (n + 2) - 1

end

end A008854.P12664190420362899280

namespace A008854

/-- `A047217(n+2)-1` -/
def P12664190420362899280.Spec : Prop :=
  ∀ n, P12664190420362899280.a n = A008854 (n + 1)

end A008854

/-! ## A008854.P15942696618182448020

`∑[gcd(3, n+1)]-1`
-/

namespace A008854.P15942696618182448020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A008854.P15942696618182448020

namespace A008854

/-- `∑[gcd(3, n+1)]-1` -/
def P15942696618182448020.Spec : Prop :=
  ∀ n, P15942696618182448020.a n = A008854 (n + 1)

end A008854

/-! ## A008854.P16805250083698024773

`eq[0, val(n²+1, 5)]`
-/

namespace A008854.P16805250083698024773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n ^ 2 + 1) 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A008854.P16805250083698024773

namespace A008854

/-- `eq[0, val(n²+1, 5)]` -/
def P16805250083698024773.Spec : Prop :=
  ∀ n, (P16805250083698024773.a n : ℤ) = A008854 (n + 1)

end A008854

/-! ## A008854.P10841484985234405651

`∑[or(1, n%3)]-1`
-/

namespace A008854.P10841484985234405651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n % 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A008854.P10841484985234405651

namespace A008854

/-- `∑[or(1, n%3)]-1` -/
def P10841484985234405651.Spec : Prop :=
  ∀ n, P10841484985234405651.a n = A008854 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10841484985234405651.correct : P10841484985234405651.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P10841484985234405651.f1, A008854.P10841484985234405651.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P1547487547059187111

`lt[val(n²+1, 5), 1]`
-/

namespace A008854.P1547487547059187111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n ^ 2 + 1) 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A008854.P1547487547059187111

namespace A008854

/-- `lt[val(n²+1, 5), 1]` -/
def P1547487547059187111.Spec : Prop :=
  ∀ n, (P1547487547059187111.a n : ℤ) = A008854 (n + 1)

end A008854

/-! ## A008854.P299874318880826041

`2*round(n/3)+n`
-/

namespace A008854.P299874318880826041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway ((n : ℚ) / 3) + (n : ℤ)

end

end A008854.P299874318880826041

namespace A008854

/-- `2*round(n/3)+n` -/
def P299874318880826041.Spec : Prop :=
  ∀ n, P299874318880826041.a n = A008854 (n + 1)

end A008854

/-! ## A008854.P15062083018416085548

`comp[∑[gcd(2, n)²]-2]`
-/

namespace A008854.P15062083018416085548
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A008854.P15062083018416085548

namespace A008854

/-- `comp[∑[gcd(2, n)²]-2]` -/
def P15062083018416085548.Spec : Prop :=
  ∀ n, (P15062083018416085548.a n : ℤ) = A008854 (n + 1)

end A008854

/-! ## A008854.P14824010242403724198

`a(n-3)+5` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A008854.P14824010242403724198
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  a (n - 3) + 5

end

end A008854.P14824010242403724198

namespace A008854

/-- `a(n-3)+5` -/
def P14824010242403724198.Spec : Prop :=
  ∀ n, (P14824010242403724198.a n : ℤ) = A008854 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14824010242403724198.correct : P14824010242403724198.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P14824010242403724198.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P8804108393895041297

`∑[abs(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1`
-/

namespace A008854.P8804108393895041297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008854.P8804108393895041297

namespace A008854

/-- `∑[abs(a(n-3))]` -/
def P8804108393895041297.Spec : Prop :=
  ∀ n, (P8804108393895041297.a n : ℤ) = A008854 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8804108393895041297.correct : P8804108393895041297.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P8804108393895041297.f1, A008854.P8804108393895041297.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P8175504881669224396

`∑[or(1, a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A008854.P8175504881669224396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f1 =>
  Nat.lor 1 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008854.P8175504881669224396

namespace A008854

/-- `∑[or(1, a(n-3))]` -/
def P8175504881669224396.Spec : Prop :=
  ∀ n, (P8175504881669224396.a n : ℤ) = A008854 (n + 1)

end A008854

/-! ## A008854.P7546373365188187519

`∑[dr(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1`
-/

namespace A008854.P7546373365188187519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 1] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008854.P7546373365188187519

namespace A008854

/-- `∑[dr(a(n-3))]` -/
def P7546373365188187519.Spec : Prop :=
  ∀ n, (P7546373365188187519.a n : ℤ) = A008854 (n + 1)

end A008854

/-! ## A008854.P7527597655855651763

`∑[floor(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A008854.P7527597655855651763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008854.P7527597655855651763

namespace A008854

/-- `∑[floor(a(n-3))]` -/
def P7527597655855651763.Spec : Prop :=
  ∀ n, (P7527597655855651763.a n : ℤ) = A008854 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7527597655855651763.correct : P7527597655855651763.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P7527597655855651763.f1, A008854.P7527597655855651763.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P17350524255109198064

`∑[ceil(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A008854.P17350524255109198064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008854.P17350524255109198064

namespace A008854

/-- `∑[ceil(a(n-3))]` -/
def P17350524255109198064.Spec : Prop :=
  ∀ n, (P17350524255109198064.a n : ℤ) = A008854 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17350524255109198064.correct : P17350524255109198064.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P17350524255109198064.f1, A008854.P17350524255109198064.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P4426059311268092172

`∑[round(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1`

`round` is left out, it is the identity on integers.
-/

namespace A008854.P4426059311268092172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008854.P4426059311268092172

namespace A008854

/-- `∑[round(a(n-3))]` -/
def P4426059311268092172.Spec : Prop :=
  ∀ n, (P4426059311268092172.a n : ℤ) = A008854 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4426059311268092172.correct : P4426059311268092172.Spec := by
  sequence_tactic Tactics.keepers_merged [A008854] [A008854.P4426059311268092172.f1, A008854.P4426059311268092172.a, A008854.P2222206027881671294.a] []

end A008854

/-! ## A008854.P51478213776779751

`comp[5*n-a(n-1)]` with `a(0)=2`
-/

namespace A008854.P51478213776779751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  (5 * n : ℤ) - f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A008854.P51478213776779751

namespace A008854

/-- `comp[5*n-a(n-1)]` -/
def P51478213776779751.Spec : Prop :=
  ∀ n, (P51478213776779751.a n : ℤ) = A008854 (n + 1)

end A008854

/-! ## A008854.P2306550814745472658

`comp[∑[(a(n-1)-3)²]]` with `a(0)=2`
-/

namespace A008854.P2306550814745472658
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  (f2 (n - 1) - 3) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A008854.P2306550814745472658

namespace A008854

/-- `comp[∑[(a(n-1)-3)²]]` -/
def P2306550814745472658.Spec : Prop :=
  ∀ n, (P2306550814745472658.a n : ℤ) = A008854 (n + 1)

end A008854

/-!
# A008855: Triangle T(n,k), n>=1, read by rows, where T(n,k) is the number of lattice polygons with area n and perimeter 2*k.

The programs for A008855, there is no canonical definition to state claims against.
-/

/-! ## A008855.P9535967804863165617

`filter[A259857(n+1), A275606(#)]`
-/

namespace A008855.P9535967804863165617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A275606 (f1 j).toNat = 1) n)

end

end A008855.P9535967804863165617

/-!
# A008856: Numbers n such that n^3 and n have same last 2 digits.

The programs for A008856, the canonical program `A008856.P739299684395449640` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008856 has offset 1).

The definition of A008856 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008856.P8407932602016717344

`ogf((x+23x^2+x^3+24x^4+2x^5+24x^6+x^7+23x^8+x^9)/(1-x-x^9+x^10))`
-/

namespace A008856.P8407932602016717344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 23, 1, 24, 2, 24, 1, 23, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A008856.P8407932602016717344

namespace A008856

/-- `ogf((x+23x^2+x^3+24x^4+2x^5+24x^6+x^7+23x^8+x^9)/(1-x-x^9+x^10))` -/
def P8407932602016717344.Spec : Prop :=
  ∀ n, P8407932602016717344.a n = A008856 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8407932602016717344.correct : P8407932602016717344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008856, Nat.add_sub_cancel, A008856.P8407932602016717344.a, A008856.P739299684395449640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008856

/-! ## A008856.P739299684395449640

`a(n-1)+a(n-9)-a(n-10)` with `a(0)=0, a(1)=1, a(2)=24, a(3)=25, a(4)=49, a(5)=51, a(6)=75, a(7)=76, a(8)=99, a(9)=100`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008856

/-- `a(n-1)+a(n-9)-a(n-10)` -/
def P739299684395449640.Spec : Prop :=
  ∀ n, P739299684395449640.a n = A008856 (n + 1)

theorem P739299684395449640.correct : P739299684395449640.Spec := by
  intro n
  simp only [A008856, Nat.add_sub_cancel]

end A008856

/-! ## A008856.P510486383237639029

`∩[A033819(n+1), A206331(n)]`
-/

namespace A008856.P510486383237639029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206331 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008856.P510486383237639029

namespace A008856

/-- `∩[A033819(n+1), A206331(n)]` -/
def P510486383237639029.Spec : Prop :=
  ∀ n, (P510486383237639029.a n : ℤ) = A008856 (n + 1)

end A008856

/-! ## A008856.P3914553205937541973

`A033819(n+5)%∑[A122902(n+1)]`
-/

namespace A008856.P3914553205937541973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033819 (n + 5)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A008856.P3914553205937541973

namespace A008856

/-- `A033819(n+5)%∑[A122902(n+1)]` -/
def P3914553205937541973.Spec : Prop :=
  ∀ n, P3914553205937541973.a n = A008856 (n + 1)

end A008856

/-! ## A008856.P9953272256336802250

`A033819(n+5)%A000124(A002593(n))`
-/

namespace A008856.P9953272256336802250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033819 (n + 5)) (A000124 (A002593 n).toNat)

end

end A008856.P9953272256336802250

namespace A008856

/-- `A033819(n+5)%A000124(A002593(n))` -/
def P9953272256336802250.Spec : Prop :=
  ∀ n, P9953272256336802250.a n = A008856 (n + 1)

end A008856

/-!
# A008857: a(n) = floor(n/9)*ceiling(n/9).

The programs for A008857, the canonical program `A008857.P1218785659426205568` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008857 has offset 0).

The definition of A008857 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n/9)*ceil(n/9)` (program `A008857.P1218785659426205568`, by `A008857.P1218785659426205568.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008857.P1218785659426205568

`floor(n/9)*ceil(n/9)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008857

/-- `floor(n/9)*ceil(n/9)` -/
def P1218785659426205568.Spec : Prop :=
  ∀ n, P1218785659426205568.a n = A008857 n

theorem P1218785659426205568.correct : P1218785659426205568.Spec := by
  intro n
  simp only [A008857]

end A008857

/-! ## A008857.P16019638740719278116

`A008737(round(2*n/3))`
-/

namespace A008857.P16019638740719278116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008737 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A008857.P16019638740719278116

namespace A008857

/-- `A008737(round(2*n/3))` -/
def P16019638740719278116.Spec : Prop :=
  ∀ n, P16019638740719278116.a n = A008857 n

end A008857

/-! ## A008857.P11930364260144811178

`A002620(A004525(A004396(A004396(n))))`
-/

namespace A008857.P11930364260144811178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A004525 (A004396 (A004396 n).toNat).toNat).toNat

end

end A008857.P11930364260144811178

namespace A008857

/-- `A002620(A004525(A004396(A004396(n))))` -/
def P11930364260144811178.Spec : Prop :=
  ∀ n, P11930364260144811178.a n = A008857 n

end A008857

/-! ## A008857.P2401312868349927882

`A008767(A105566(n+2)-1)`
-/

namespace A008857.P2401312868349927882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008767 (A105566 (n + 2) - 1).toNat

end

end A008857.P2401312868349927882

namespace A008857

/-- `A008767(A105566(n+2)-1)` -/
def P2401312868349927882.Spec : Prop :=
  ∀ n, P2401312868349927882.a n = A008857 n

end A008857

/-! ## A008857.P16780135821552457167

`A126696(A007095(n))`
-/

namespace A008857.P16780135821552457167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126696 (A007095 n).toNat

end

end A008857.P16780135821552457167

namespace A008857

/-- `A126696(A007095(n))` -/
def P16780135821552457167.Spec : Prop :=
  ∀ n, P16780135821552457167.a n = A008857 n

end A008857

/-!
# A008858: Number of equilibrium configurations for n bodies, each with a radial force from the center, with an opposite force acting radially from center of configuration.

The programs for A008858, there is no canonical definition to state claims against.
-/

/-! ## A008858.P1817610311719251307

`A035341(n)-A362607(2*n)`
-/

namespace A008858.P1817610311719251307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035341 n - A362607 (2 * n)

end

end A008858.P1817610311719251307

/-!
# A008859: a(n) = Sum_{k=0..6} binomial(n,k).

The programs for A008859, the canonical program `A008859.P12512463086137342957` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008859 has offset 0).

The definition of A008859 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[6, C(n, #)]` (program `A008859.P12512463086137342957`, by `A008859.P12512463086137342957.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008859.P12512463086137342957

`∑{#}[6, C(n, #)]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008859

/-- `∑{#}[6, C(n, #)]` -/
def P12512463086137342957.Spec : Prop :=
  ∀ n, (P12512463086137342957.a n : ℤ) = A008859 n

theorem P12512463086137342957.correct : P12512463086137342957.Spec := by
  intro n
  simp only [A008859]

end A008859

/-! ## A008859.P14871877790449956742

`ogf((1-5x+11x^2-13x^3+9x^4-3x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A008859.P14871877790449956742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 11, -13, 9, -3, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A008859.P14871877790449956742

namespace A008859

/-- `ogf((1-5x+11x^2-13x^3+9x^4-3x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14871877790449956742.Spec : Prop :=
  ∀ n, P14871877790449956742.a n = A008859 n

end A008859

/-! ## A008859.P14957720110934266118

`a(n-1)+A006261(n-1)` with `a(0)=1`
-/

namespace A008859.P14957720110934266118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A006261 (n - 1)

end

end A008859.P14957720110934266118

namespace A008859

/-- `a(n-1)+A006261(n-1)` -/
def P14957720110934266118.Spec : Prop :=
  ∀ n, P14957720110934266118.a n = A008859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14957720110934266118.correct : P14957720110934266118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008859] [A008859.P14957720110934266118.a, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a] [A006261, A006261.P13547776378693671918.f1, A006261.P13547776378693671918.a]

end A008859

/-! ## A008859.P10332426197918837587

`Δ[A008860(n)]`
-/

namespace A008859.P10332426197918837587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008859.P10332426197918837587

namespace A008859

/-- `Δ[A008860(n)]` -/
def P10332426197918837587.Spec : Prop :=
  ∀ n, P10332426197918837587.a n = A008859 n

end A008859

/-! ## A008859.P17057351887031945495

`A115567(n)+1`
-/

namespace A008859.P17057351887031945495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115567 n + 1

end

end A008859.P17057351887031945495

namespace A008859

/-- `A115567(n)+1` -/
def P17057351887031945495.Spec : Prop :=
  ∀ n, P17057351887031945495.a n = A008859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17057351887031945495.correct : P17057351887031945495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008859] [A008859.P17057351887031945495.a, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a] [A115567, A115567.P1554515345994280395.a]

end A008859

/-! ## A008859.P2751239049596719914

`A362194(n)+n`
-/

namespace A008859.P2751239049596719914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362194 n + (n : ℤ)

end

end A008859.P2751239049596719914

namespace A008859

/-- `A362194(n)+n` -/
def P2751239049596719914.Spec : Prop :=
  ∀ n, P2751239049596719914.a n = A008859 n

/-- Found by the tactic `unfold_references`. -/
theorem P2751239049596719914.correct : P2751239049596719914.Spec := by
  intro n
  simp only [A008859, Nat.add_sub_cancel, A008859.P2751239049596719914.a, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a, A362194, A362194.P824322354515658544.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008859

/-! ## A008859.P12645535086867516531

`A006261(n)+C(n, 6)`
-/

namespace A008859.P12645535086867516531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006261 n + (Nat.choose n 6 : ℤ)

end

end A008859.P12645535086867516531

namespace A008859

/-- `A006261(n)+C(n, 6)` -/
def P12645535086867516531.Spec : Prop :=
  ∀ n, P12645535086867516531.a n = A008859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12645535086867516531.correct : P12645535086867516531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008859] [A008859.P12645535086867516531.a, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a] [A006261, A006261.P13547776378693671918.f1, A006261.P13547776378693671918.a]

end A008859

/-! ## A008859.P3833481580302201002

`(∑[A059174(n)]+1)/2`
-/

namespace A008859.P3833481580302201002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059174 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A008859.P3833481580302201002

namespace A008859

/-- `(∑[A059174(n)]+1)/2` -/
def P3833481580302201002.Spec : Prop :=
  ∀ n, P3833481580302201002.a n = (A008859 n : ℚ)

end A008859

/-! ## A008859.P11485236834538679913

`A006261(n)+A000579(n)`
-/

namespace A008859.P11485236834538679913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006261 n + A000579 n

end

end A008859.P11485236834538679913

namespace A008859

/-- `A006261(n)+A000579(n)` -/
def P11485236834538679913.Spec : Prop :=
  ∀ n, P11485236834538679913.a n = A008859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11485236834538679913.correct : P11485236834538679913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008859] [A008859.P11485236834538679913.a, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a] [A000579, A000579.P13663713855180125612.a, A006261, A006261.P13547776378693671918.f1, A006261.P13547776378693671918.a]

end A008859

/-! ## A008859.P7143083828789256294

`A000579(n)+A057703(n)+1`
-/

namespace A008859.P7143083828789256294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000579 n + (A057703 n + 1)

end

end A008859.P7143083828789256294

namespace A008859

/-- `A000579(n)+A057703(n)+1` -/
def P7143083828789256294.Spec : Prop :=
  ∀ n, P7143083828789256294.a n = A008859 n

end A008859

/-! ## A008859.P16358950943180828925

`A008860(n+1)-A008860(n)`
-/

namespace A008859.P16358950943180828925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 (n + 1) - A008860 n

end

end A008859.P16358950943180828925

namespace A008859

/-- `A008860(n+1)-A008860(n)` -/
def P16358950943180828925.Spec : Prop :=
  ∀ n, P16358950943180828925.a n = A008859 n

end A008859

/-! ## A008859.P414266372248857604

`A000579(n)+A362193(n)+n`
-/

namespace A008859.P414266372248857604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000579 n + (A362193 n + (n : ℤ))

end

end A008859.P414266372248857604

namespace A008859

/-- `A000579(n)+A362193(n)+n` -/
def P414266372248857604.Spec : Prop :=
  ∀ n, P414266372248857604.a n = A008859 n

end A008859

/-! ## A008859.P15580488968139767626

`A188557(n+1)-A188556(n+1)`
-/

namespace A008859.P15580488968139767626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188557 (n + 1) - A188556 (n + 1)

end

end A008859.P15580488968139767626

namespace A008859

/-- `A188557(n+1)-A188556(n+1)` -/
def P15580488968139767626.Spec : Prop :=
  ∀ n, P15580488968139767626.a n = A008859 n

end A008859

/-! ## A008859.P18237518587068120451

`A006261(n)-(A057703(n)-A115567(n))`
-/

namespace A008859.P18237518587068120451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006261 n - (A057703 n - A115567 n)

end

end A008859.P18237518587068120451

namespace A008859

/-- `A006261(n)-(A057703(n)-A115567(n))` -/
def P18237518587068120451.Spec : Prop :=
  ∀ n, P18237518587068120451.a n = A008859 n

end A008859

/-! ## A008859.P13995377571177715716

`A006261(n)+∑[A000389(n)]-A000389(n)`
-/

namespace A008859.P13995377571177715716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006261 n + (∑ j ∈ Finset.range (n + 1), f1 j - A000389 n)

end

end A008859.P13995377571177715716

namespace A008859

/-- `A006261(n)+∑[A000389(n)]-A000389(n)` -/
def P13995377571177715716.Spec : Prop :=
  ∀ n, P13995377571177715716.a n = A008859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13995377571177715716.correct : P13995377571177715716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008859] [A008859.P13995377571177715716.f1, A008859.P13995377571177715716.a, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a] [A000389, A000389.P15450220129395289428.a, A006261, A006261.P13547776378693671918.f1, A006261.P13547776378693671918.a]

end A008859

/-! ## A008859.P11402029197367251521

`Δ[A116082(n)]`
-/

namespace A008859.P11402029197367251521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116082 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008859.P11402029197367251521

namespace A008859

/-- `Δ[A116082(n)]` -/
def P11402029197367251521.Spec : Prop :=
  ∀ n, P11402029197367251521.a n = A008859 n

end A008859

/-! ## A008859.P9695492307943775732

`Δ[Δ[A008861(n)]]`
-/

namespace A008859.P9695492307943775732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008861 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008859.P9695492307943775732

namespace A008859

/-- `Δ[Δ[A008861(n)]]` -/
def P9695492307943775732.Spec : Prop :=
  ∀ n, P9695492307943775732.a n = A008859 n

end A008859

/-! ## A008859.P782066505274067186

`Δ[A362195(n)]+1`
-/

namespace A008859.P782066505274067186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A008859.P782066505274067186

namespace A008859

/-- `Δ[A362195(n)]+1` -/
def P782066505274067186.Spec : Prop :=
  ∀ n, P782066505274067186.a n = A008859 n

end A008859

/-! ## A008859.P6284553555266816486

`A116082(n+1)-A116082(n)`
-/

namespace A008859.P6284553555266816486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116082 (n + 1) - A116082 n

end

end A008859.P6284553555266816486

namespace A008859

/-- `A116082(n+1)-A116082(n)` -/
def P6284553555266816486.Spec : Prop :=
  ∀ n, P6284553555266816486.a n = A008859 n

end A008859

/-! ## A008859.P10556565820225419351

`A000579(n+1)+A000127(n+1)`
-/

namespace A008859.P10556565820225419351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000579 (n + 1) + A000127 (n + 1)

end

end A008859.P10556565820225419351

namespace A008859

/-- `A000579(n+1)+A000127(n+1)` -/
def P10556565820225419351.Spec : Prop :=
  ∀ n, P10556565820225419351.a n = A008859 n

end A008859

/-!
# A008860: a(n) = Sum_{k=0..7} binomial(n,k).

The programs for A008860, the canonical program `A008860.P15758812656111209003` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008860 has offset 0).

The definition of A008860 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[7, C(n, #)]` (program `A008860.P15758812656111209003`, by `A008860.P15758812656111209003.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008860.P15758812656111209003

`∑{#}[7, C(n, #)]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008860

/-- `∑{#}[7, C(n, #)]` -/
def P15758812656111209003.Spec : Prop :=
  ∀ n, (P15758812656111209003.a n : ℤ) = A008860 n

theorem P15758812656111209003.correct : P15758812656111209003.Spec := by
  intro n
  simp only [A008860]

end A008860

/-! ## A008860.P13649808496464848794

`ogf((1-6x+16x^2-24x^3+22x^4-12x^5+4x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A008860.P13649808496464848794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 16, -24, 22, -12, 4] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A008860.P13649808496464848794

namespace A008860

/-- `ogf((1-6x+16x^2-24x^3+22x^4-12x^5+4x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P13649808496464848794.Spec : Prop :=
  ∀ n, P13649808496464848794.a n = A008860 n

end A008860

/-! ## A008860.P4448713292189015863

`Δ[A008861(n)]`
-/

namespace A008860.P4448713292189015863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008860.P4448713292189015863

namespace A008860

/-- `Δ[A008861(n)]` -/
def P4448713292189015863.Spec : Prop :=
  ∀ n, P4448713292189015863.a n = A008860 n

end A008860

/-! ## A008860.P17077311592742707620

`1+A116082(n)`
-/

namespace A008860.P17077311592742707620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A116082 n

end

end A008860.P17077311592742707620

namespace A008860

/-- `1+A116082(n)` -/
def P17077311592742707620.Spec : Prop :=
  ∀ n, P17077311592742707620.a n = A008860 n

end A008860

/-! ## A008860.P6928472156891796215

`A362195(n)+n`
-/

namespace A008860.P6928472156891796215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362195 n + (n : ℤ)

end

end A008860.P6928472156891796215

namespace A008860

/-- `A362195(n)+n` -/
def P6928472156891796215.Spec : Prop :=
  ∀ n, P6928472156891796215.a n = A008860 n

end A008860

/-! ## A008860.P18332775515594479900

`A008859(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A008860.P18332775515594479900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008859 (n - 1) + a (n - 1)

end

end A008860.P18332775515594479900

namespace A008860

/-- `A008859(n-1)+a(n-1)` -/
def P18332775515594479900.Spec : Prop :=
  ∀ n, P18332775515594479900.a n = A008860 n

end A008860

/-! ## A008860.P4786632119311626894

`∑[A008859(A028310(n)-1)]`
-/

namespace A008860.P4786632119311626894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008860.P4786632119311626894

namespace A008860

/-- `∑[A008859(A028310(n)-1)]` -/
def P4786632119311626894.Spec : Prop :=
  ∀ n, P4786632119311626894.a n = A008860 n

end A008860

/-! ## A008860.P12216042673232936095

`A006261(n)+∑[A000579(n)]`
-/

namespace A008860.P12216042673232936095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006261 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008860.P12216042673232936095

namespace A008860

/-- `A006261(n)+∑[A000579(n)]` -/
def P12216042673232936095.Spec : Prop :=
  ∀ n, P12216042673232936095.a n = A008860 n

end A008860

/-! ## A008860.P15137412269274773779

`A008861(n+1)-A008861(n)`
-/

namespace A008860.P15137412269274773779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008861 (n + 1) - A008861 n

end

end A008860.P15137412269274773779

namespace A008860

/-- `A008861(n+1)-A008861(n)` -/
def P15137412269274773779.Spec : Prop :=
  ∀ n, P15137412269274773779.a n = A008860 n

end A008860

/-! ## A008860.P12887097165581280845

`∑[A008859(n)]+1-A008859(n)`
-/

namespace A008860.P12887097165581280845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A008859 n)

end

end A008860.P12887097165581280845

namespace A008860

/-- `∑[A008859(n)]+1-A008859(n)` -/
def P12887097165581280845.Spec : Prop :=
  ∀ n, P12887097165581280845.a n = A008860 n

end A008860

/-! ## A008860.P5290302947275304674

`A188558(n+1)-A188557(n+1)`
-/

namespace A008860.P5290302947275304674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188558 (n + 1) - A188557 (n + 1)

end

end A008860.P5290302947275304674

namespace A008860

/-- `A188558(n+1)-A188557(n+1)` -/
def P5290302947275304674.Spec : Prop :=
  ∀ n, P5290302947275304674.a n = A008860 n

end A008860

/-! ## A008860.P15161594466227382574

`Δ[A116690(n)]`
-/

namespace A008860.P15161594466227382574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116690 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008860.P15161594466227382574

namespace A008860

/-- `Δ[A116690(n)]` -/
def P15161594466227382574.Spec : Prop :=
  ∀ n, P15161594466227382574.a n = A008860 n

end A008860

/-! ## A008860.P11080258807026912034

`Δ[Δ[A008862(n)]]`
-/

namespace A008860.P11080258807026912034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008862 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008860.P11080258807026912034

namespace A008860

/-- `Δ[Δ[A008862(n)]]` -/
def P11080258807026912034.Spec : Prop :=
  ∀ n, P11080258807026912034.a n = A008860 n

end A008860

/-! ## A008860.P15677782768670530556

`Δ[Δ[A362197(n)]]`
-/

namespace A008860.P15677782768670530556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362197 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008860.P15677782768670530556

namespace A008860

/-- `Δ[Δ[A362197(n)]]` -/
def P15677782768670530556.Spec : Prop :=
  ∀ n, P15677782768670530556.a n = A008860 n

end A008860

/-! ## A008860.P10064458048953414581

`Δ[A362196(n)]+1`
-/

namespace A008860.P10064458048953414581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A008860.P10064458048953414581

namespace A008860

/-- `Δ[A362196(n)]+1` -/
def P10064458048953414581.Spec : Prop :=
  ∀ n, P10064458048953414581.a n = A008860 n

end A008860

/-! ## A008860.P9246737072422318813

`A116690(n+1)-A116690(n)`
-/

namespace A008860.P9246737072422318813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116690 (n + 1) - A116690 n

end

end A008860.P9246737072422318813

namespace A008860

/-- `A116690(n+1)-A116690(n)` -/
def P9246737072422318813.Spec : Prop :=
  ∀ n, P9246737072422318813.a n = A008860 n

end A008860

/-! ## A008860.P995084916197839064

`Δ[A188559(n+1)]-A188557(n+1)`
-/

namespace A008860.P995084916197839064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188559 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A188557 (n + 1)

end

end A008860.P995084916197839064

namespace A008860

/-- `Δ[A188559(n+1)]-A188557(n+1)` -/
def P995084916197839064.Spec : Prop :=
  ∀ n, P995084916197839064.a n = A008860 n

end A008860

/-! ## A008860.P12033441200613663964

`Δ[A188559(n+1)-A188558(n+1)]`
-/

namespace A008860.P12033441200613663964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188559 (n + 1) - A188558 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008860.P12033441200613663964

namespace A008860

/-- `Δ[A188559(n+1)-A188558(n+1)]` -/
def P12033441200613663964.Spec : Prop :=
  ∀ n, P12033441200613663964.a n = A008860 n

end A008860

/-! ## A008860.P7351478598395798904

`A188558(n+1)+A188558(n+1)-A188558(n+2)`
-/

namespace A008860.P7351478598395798904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188558 (n + 1) + (A188558 (n + 1) - A188558 (n + 2))

end

end A008860.P7351478598395798904

namespace A008860

/-- `A188558(n+1)+A188558(n+1)-A188558(n+2)` -/
def P7351478598395798904.Spec : Prop :=
  ∀ n, P7351478598395798904.a n = A008860 n

end A008860

/-! ## A008860.P4794040719373204202

`A188559(n+2)-(A188559(n+1)+A188557(n+1))`
-/

namespace A008860.P4794040719373204202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188559 (n + 2) - (A188559 (n + 1) + A188557 (n + 1))

end

end A008860.P4794040719373204202

namespace A008860

/-- `A188559(n+2)-(A188559(n+1)+A188557(n+1))` -/
def P4794040719373204202.Spec : Prop :=
  ∀ n, P4794040719373204202.a n = A008860 n

end A008860

/-!
# A008861: a(n) = Sum_{k=0..8} binomial(n,k).

The programs for A008861, the canonical program `A008861.P1219759825960697958` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008861 has offset 0).

The definition of A008861 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[8, C(n, #)]` (program `A008861.P1219759825960697958`, by `A008861.P1219759825960697958.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008861.P1219759825960697958

`∑{#}[8, C(n, #)]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008861

/-- `∑{#}[8, C(n, #)]` -/
def P1219759825960697958.Spec : Prop :=
  ∀ n, (P1219759825960697958.a n : ℤ) = A008861 n

theorem P1219759825960697958.correct : P1219759825960697958.Spec := by
  intro n
  simp only [A008861]

end A008861

/-! ## A008861.P5090272329445930072

`ogf((1-7x+22x^2-40x^3+46x^4-34x^5+16x^6-4x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A008861.P5090272329445930072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 22, -40, 46, -34, 16, -4, 1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A008861.P5090272329445930072

namespace A008861

/-- `ogf((1-7x+22x^2-40x^3+46x^4-34x^5+16x^6-4x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P5090272329445930072.Spec : Prop :=
  ∀ n, P5090272329445930072.a n = A008861 n

end A008861

/-! ## A008861.P15212090599592052665

`Δ[A008862(n)]`
-/

namespace A008861.P15212090599592052665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008862 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008861.P15212090599592052665

namespace A008861

/-- `Δ[A008862(n)]` -/
def P15212090599592052665.Spec : Prop :=
  ∀ n, P15212090599592052665.a n = A008861 n

end A008861

/-! ## A008861.P17817457367209081764

`A116690(n)+1`
-/

namespace A008861.P17817457367209081764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116690 n + 1

end

end A008861.P17817457367209081764

namespace A008861

/-- `A116690(n)+1` -/
def P17817457367209081764.Spec : Prop :=
  ∀ n, P17817457367209081764.a n = A008861 n

end A008861

/-! ## A008861.P1151330088434249864

`A362196(n)+n`
-/

namespace A008861.P1151330088434249864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362196 n + (n : ℤ)

end

end A008861.P1151330088434249864

namespace A008861

/-- `A362196(n)+n` -/
def P1151330088434249864.Spec : Prop :=
  ∀ n, P1151330088434249864.a n = A008861 n

end A008861

/-! ## A008861.P6048673474478344620

`Δ[A362197(n)]+1`
-/

namespace A008861.P6048673474478344620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362197 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A008861.P6048673474478344620

namespace A008861

/-- `Δ[A362197(n)]+1` -/
def P6048673474478344620.Spec : Prop :=
  ∀ n, P6048673474478344620.a n = A008861 n

end A008861

/-! ## A008861.P14057265660229562183

`∑[A008860(abs(1-n))]-1`
-/

namespace A008861.P14057265660229562183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A008861.P14057265660229562183

namespace A008861

/-- `∑[A008860(abs(1-n))]-1` -/
def P14057265660229562183.Spec : Prop :=
  ∀ n, P14057265660229562183.a n = A008861 n

end A008861

/-! ## A008861.P4186988550020820406

`A008860(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A008861.P4186988550020820406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008860 (n - 1) + a (n - 1)

end

end A008861.P4186988550020820406

namespace A008861

/-- `A008860(n-1)+a(n-1)` -/
def P4186988550020820406.Spec : Prop :=
  ∀ n, P4186988550020820406.a n = A008861 n

end A008861

/-! ## A008861.P9004742464630299953

`A008862(n+1)-A008862(n)`
-/

namespace A008861.P9004742464630299953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008862 (n + 1) - A008862 n

end

end A008861.P9004742464630299953

namespace A008861

/-- `A008862(n+1)-A008862(n)` -/
def P9004742464630299953.Spec : Prop :=
  ∀ n, P9004742464630299953.a n = A008861 n

end A008861

/-! ## A008861.P7795195508156890620

`A188559(n+1)-A188558(n+1)`
-/

namespace A008861.P7795195508156890620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188559 (n + 1) - A188558 (n + 1)

end

end A008861.P7795195508156890620

namespace A008861

/-- `A188559(n+1)-A188558(n+1)` -/
def P7795195508156890620.Spec : Prop :=
  ∀ n, P7795195508156890620.a n = A008861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7795195508156890620.correct : P7795195508156890620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008861] [A008861.P7795195508156890620.a, A008861.P1219759825960697958.f1, A008861.P1219759825960697958.a] [A188558, A188558.P17038073912110487584.a, A188559, A188559.P13623406085354846864.a, A188557, A188557.P16652529474012342487.a]

end A008861

/-! ## A008861.P16497087106167050144

`A008859(n)-∑[A008859(n)-A008860(n)]`
-/

namespace A008861.P16497087106167050144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n - A008860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008861.P16497087106167050144

namespace A008861

/-- `A008859(n)-∑[A008859(n)-A008860(n)]` -/
def P16497087106167050144.Spec : Prop :=
  ∀ n, P16497087106167050144.a n = A008861 n

end A008861

/-! ## A008861.P8813433563413605018

`A188559(n+1)+A188559(n+1)-A188559(n+2)`
-/

namespace A008861.P8813433563413605018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188559 (n + 1) + (A188559 (n + 1) - A188559 (n + 2))

end

end A008861.P8813433563413605018

namespace A008861

/-- `A188559(n+1)+A188559(n+1)-A188559(n+2)` -/
def P8813433563413605018.Spec : Prop :=
  ∀ n, P8813433563413605018.a n = A008861 n

end A008861

/-! ## A008861.P2526025418663956690

`Δ[Δ[A008863(n)]]`
-/

namespace A008861.P2526025418663956690
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008863 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008861.P2526025418663956690

namespace A008861

/-- `Δ[Δ[A008863(n)]]` -/
def P2526025418663956690.Spec : Prop :=
  ∀ n, P2526025418663956690.a n = A008861 n

end A008861

/-! ## A008861.P10649172518285765079

`Δ[Δ[Δ[A219531(n)]]]`
-/

namespace A008861.P10649172518285765079
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219531 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008861.P10649172518285765079

namespace A008861

/-- `Δ[Δ[Δ[A219531(n)]]]` -/
def P10649172518285765079.Spec : Prop :=
  ∀ n, P10649172518285765079.a n = A008861 n

end A008861

/-! ## A008861.P7353935696824646584

`2^n-A035041(n)`
-/

namespace A008861.P7353935696824646584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A035041 n

end

end A008861.P7353935696824646584

namespace A008861

/-- `2^n-A035041(n)` -/
def P7353935696824646584.Spec : Prop :=
  ∀ n, P7353935696824646584.a n = A008861 n

/-- Found by the tactic `unfold_references`. -/
theorem P7353935696824646584.correct : P7353935696824646584.Spec := by
  intro n
  simp only [A008861, Nat.add_sub_cancel, A008861.P7353935696824646584.a, A008861.P1219759825960697958.f1, A008861.P1219759825960697958.a, A035041, A035041.P5013102862860512790.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008861

/-! ## A008861.P14316417069270813161

`A000225(n)+1-A035041(n)`
-/

namespace A008861.P14316417069270813161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A035041 n)

end

end A008861.P14316417069270813161

namespace A008861

/-- `A000225(n)+1-A035041(n)` -/
def P14316417069270813161.Spec : Prop :=
  ∀ n, P14316417069270813161.a n = A008861 n

/-- Found by the tactic `unfold_references`. -/
theorem P14316417069270813161.correct : P14316417069270813161.Spec := by
  intro n
  simp only [A008861, Nat.add_sub_cancel, A008861.P14316417069270813161.a, A008861.P1219759825960697958.f1, A008861.P1219759825960697958.a, A000225, A000225.P6535533121115206393.a, A035041, A035041.P5013102862860512790.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008861

/-! ## A008861.P7656834352811289722

`A000325(n)+n-A035041(n)`
-/

namespace A008861.P7656834352811289722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 n + ((n : ℤ) - A035041 n)

end

end A008861.P7656834352811289722

namespace A008861

/-- `A000325(n)+n-A035041(n)` -/
def P7656834352811289722.Spec : Prop :=
  ∀ n, P7656834352811289722.a n = A008861 n

/-- Found by the tactic `unfold_references`. -/
theorem P7656834352811289722.correct : P7656834352811289722.Spec := by
  intro n
  simp only [A008861, Nat.add_sub_cancel, A008861.P7656834352811289722.a, A008861.P1219759825960697958.f1, A008861.P1219759825960697958.a, A000325, A000325.P17729744711211405807.a, A035041, A035041.P5013102862860512790.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008861

/-! ## A008861.P93559438804144934

`A000079(n)+A035042(n)-A035042(n+1)`
-/

namespace A008861.P93559438804144934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (A035042 n - A035042 (n + 1))

end

end A008861.P93559438804144934

namespace A008861

/-- `A000079(n)+A035042(n)-A035042(n+1)` -/
def P93559438804144934.Spec : Prop :=
  ∀ n, P93559438804144934.a n = A008861 n

end A008861

/-! ## A008861.P16638059986283673487

`A036563(n+1)-(A036563(n)+A035041(n))`
-/

namespace A008861.P16638059986283673487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036563 (n + 1) - (A036563 n + A035041 n)

end

end A008861.P16638059986283673487

namespace A008861

/-- `A036563(n+1)-(A036563(n)+A035041(n))` -/
def P16638059986283673487.Spec : Prop :=
  ∀ n, P16638059986283673487.a n = A008861 n

/-- Found by the tactic `unfold_references`. -/
theorem P16638059986283673487.correct : P16638059986283673487.Spec := by
  intro n
  simp only [A008861, Nat.add_sub_cancel, A008861.P16638059986283673487.a, A008861.P1219759825960697958.f1, A008861.P1219759825960697958.a, A035041, A035041.P5013102862860512790.a, A036563, A036563.P16747850807333830855.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A008861

/-! ## A008861.P3987725195682467850

`A007051(n)-(A035041(n)+A000392(n+1))`
-/

namespace A008861.P3987725195682467850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - (A035041 n + A000392 (n + 1))

end

end A008861.P3987725195682467850

namespace A008861

/-- `A007051(n)-(A035041(n)+A000392(n+1))` -/
def P3987725195682467850.Spec : Prop :=
  ∀ n, P3987725195682467850.a n = A008861 n

end A008861

/-!
# A008862: a(n) = Sum_{k=0..9} binomial(n,k).

The programs for A008862, the canonical program `A008862.P15353461690060850890` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008862 has offset 0).

The definition of A008862 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[9, C(n, #)]` (program `A008862.P15353461690060850890`, by `A008862.P15353461690060850890.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008862.P15353461690060850890

`∑{#}[9, C(n, #)]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008862

/-- `∑{#}[9, C(n, #)]` -/
def P15353461690060850890.Spec : Prop :=
  ∀ n, (P15353461690060850890.a n : ℤ) = A008862 n

theorem P15353461690060850890.correct : P15353461690060850890.Spec := by
  intro n
  simp only [A008862]

end A008862

/-! ## A008862.P12195785558089499927

`ogf((1-8x+29x^2-62x^3+86x^4-80x^5+50x^6-20x^7+5x^8)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A008862.P12195785558089499927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, 29, -62, 86, -80, 50, -20, 5] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A008862.P12195785558089499927

namespace A008862

/-- `ogf((1-8x+29x^2-62x^3+86x^4-80x^5+50x^6-20x^7+5x^8)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P12195785558089499927.Spec : Prop :=
  ∀ n, P12195785558089499927.a n = A008862 n

end A008862

/-! ## A008862.P13641227949203221431

`A362197(n)+n`
-/

namespace A008862.P13641227949203221431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362197 n + (n : ℤ)

end

end A008862.P13641227949203221431

namespace A008862

/-- `A362197(n)+n` -/
def P13641227949203221431.Spec : Prop :=
  ∀ n, P13641227949203221431.a n = A008862 n

end A008862

/-! ## A008862.P15109180093103356418

`A008861(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A008862.P15109180093103356418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008861 (n - 1) + a (n - 1)

end

end A008862.P15109180093103356418

namespace A008862

/-- `A008861(n-1)+a(n-1)` -/
def P15109180093103356418.Spec : Prop :=
  ∀ n, P15109180093103356418.a n = A008862 n

end A008862

/-! ## A008862.P9878510772797402036

`A116690(n)+A115205(n)`
-/

namespace A008862.P9878510772797402036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116690 n + A115205 n

end

end A008862.P9878510772797402036

namespace A008862

/-- `A116690(n)+A115205(n)` -/
def P9878510772797402036.Spec : Prop :=
  ∀ n, P9878510772797402036.a n = A008862 n

end A008862

/-! ## A008862.P5116806077428238323

`∑[A008861(n)]+1-A008861(n)`
-/

namespace A008862.P5116806077428238323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A008861 n)

end

end A008862.P5116806077428238323

namespace A008862

/-- `∑[A008861(n)]+1-A008861(n)` -/
def P5116806077428238323.Spec : Prop :=
  ∀ n, P5116806077428238323.a n = A008862 n

end A008862

/-! ## A008862.P4231118163056175384

`A008860(n)-∑[A008860(n)-A008861(n)]`
-/

namespace A008862.P4231118163056175384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 n - A008861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008862.P4231118163056175384

namespace A008862

/-- `A008860(n)-∑[A008860(n)-A008861(n)]` -/
def P4231118163056175384.Spec : Prop :=
  ∀ n, P4231118163056175384.a n = A008862 n

end A008862

/-! ## A008862.P9124738636023582906

`Δ[A008863(n)]`
-/

namespace A008862.P9124738636023582906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008863 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008862.P9124738636023582906

namespace A008862

/-- `Δ[A008863(n)]` -/
def P9124738636023582906.Spec : Prop :=
  ∀ n, P9124738636023582906.a n = A008862 n

end A008862

/-! ## A008862.P740012916644670251

`Δ[Δ[A219531(n)]]`
-/

namespace A008862.P740012916644670251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219531 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008862.P740012916644670251

namespace A008862

/-- `Δ[Δ[A219531(n)]]` -/
def P740012916644670251.Spec : Prop :=
  ∀ n, P740012916644670251.a n = A008862 n

end A008862

/-! ## A008862.P1354865871501660654

`A008863(n+1)-A008863(n)`
-/

namespace A008862.P1354865871501660654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008863 (n + 1) - A008863 n

end

end A008862.P1354865871501660654

namespace A008862

/-- `A008863(n+1)-A008863(n)` -/
def P1354865871501660654.Spec : Prop :=
  ∀ n, P1354865871501660654.a n = A008862 n

end A008862

/-! ## A008862.P4832989610792633198

`Δ[Δ[Δ[A219615(n)]]]`
-/

namespace A008862.P4832989610792633198
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219615 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008862.P4832989610792633198

namespace A008862

/-- `Δ[Δ[Δ[A219615(n)]]]` -/
def P4832989610792633198.Spec : Prop :=
  ∀ n, P4832989610792633198.a n = A008862 n

end A008862

/-! ## A008862.P11421771609290846516

`2^n-A035042(n)`
-/

namespace A008862.P11421771609290846516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A035042 n

end

end A008862.P11421771609290846516

namespace A008862

/-- `2^n-A035042(n)` -/
def P11421771609290846516.Spec : Prop :=
  ∀ n, P11421771609290846516.a n = A008862 n

end A008862

/-! ## A008862.P17152840116910136613

`A000225(n)+1-A035042(n)`
-/

namespace A008862.P17152840116910136613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A035042 n)

end

end A008862.P17152840116910136613

namespace A008862

/-- `A000225(n)+1-A035042(n)` -/
def P17152840116910136613.Spec : Prop :=
  ∀ n, P17152840116910136613.a n = A008862 n

end A008862

/-! ## A008862.P101047875404654501

`A000325(n)+n-A035042(n)`
-/

namespace A008862.P101047875404654501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 n + ((n : ℤ) - A035042 n)

end

end A008862.P101047875404654501

namespace A008862

/-- `A000325(n)+n-A035042(n)` -/
def P101047875404654501.Spec : Prop :=
  ∀ n, P101047875404654501.a n = A008862 n

end A008862

/-! ## A008862.P7372513855172056494

`A000125(n)+A002663(n)-A035042(n)`
-/

namespace A008862.P7372513855172056494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 n + (A002663 n - A035042 n)

end

end A008862.P7372513855172056494

namespace A008862

/-- `A000125(n)+A002663(n)-A035042(n)` -/
def P7372513855172056494.Spec : Prop :=
  ∀ n, P7372513855172056494.a n = A008862 n

end A008862

/-! ## A008862.P3704412069500829009

`A007051(n)-(A035042(n)+A000392(n+1))`
-/

namespace A008862.P3704412069500829009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - (A035042 n + A000392 (n + 1))

end

end A008862.P3704412069500829009

namespace A008862

/-- `A007051(n)-(A035042(n)+A000392(n+1))` -/
def P3704412069500829009.Spec : Prop :=
  ∀ n, P3704412069500829009.a n = A008862 n

end A008862

/-!
# A008863: a(n) = Sum_{k=0..10} binomial(n,k).

The programs for A008863, the canonical program `A008863.P12309723562547496454` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008863 has offset 0).

The definition of A008863 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[10, C(n, #)]` (program `A008863.P12309723562547496454`, by `A008863.P12309723562547496454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008863.P12309723562547496454

`∑{#}[10, C(n, #)]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008863

/-- `∑{#}[10, C(n, #)]` -/
def P12309723562547496454.Spec : Prop :=
  ∀ n, (P12309723562547496454.a n : ℤ) = A008863 n

theorem P12309723562547496454.correct : P12309723562547496454.Spec := by
  intro n
  simp only [A008863]

end A008863

/-! ## A008863.P16597152201755878003

`ogf((1-9x+37x^2-91x^3+148x^4-166x^5+130x^6-70x^7+25x^8-5x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`
-/

namespace A008863.P16597152201755878003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9, 37, -91, 148, -166, 130, -70, 25, -5, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] n

end

end A008863.P16597152201755878003

namespace A008863

/-- `ogf((1-9x+37x^2-91x^3+148x^4-166x^5+130x^6-70x^7+25x^8-5x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P16597152201755878003.Spec : Prop :=
  ∀ n, P16597152201755878003.a n = A008863 n

end A008863

/-! ## A008863.P3098376466240793853

`Δ[A219531(n)]`
-/

namespace A008863.P3098376466240793853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008863.P3098376466240793853

namespace A008863

/-- `Δ[A219531(n)]` -/
def P3098376466240793853.Spec : Prop :=
  ∀ n, P3098376466240793853.a n = A008863 n

end A008863

/-! ## A008863.P10720815592373183918

`A008862(n)+C(n, 10)`
-/

namespace A008863.P10720815592373183918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008862 n + (Nat.choose n 10 : ℤ)

end

end A008863.P10720815592373183918

namespace A008863

/-- `A008862(n)+C(n, 10)` -/
def P10720815592373183918.Spec : Prop :=
  ∀ n, P10720815592373183918.a n = A008863 n

end A008863

/-! ## A008863.P12153990738432448302

`A008862(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A008863.P12153990738432448302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008862 (n - 1) + a (n - 1)

end

end A008863.P12153990738432448302

namespace A008863

/-- `A008862(n-1)+a(n-1)` -/
def P12153990738432448302.Spec : Prop :=
  ∀ n, P12153990738432448302.a n = A008863 n

end A008863

/-! ## A008863.P522571837427178886

`A219531(n+1)-A219531(n)`
-/

namespace A008863.P522571837427178886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219531 (n + 1) - A219531 n

end

end A008863.P522571837427178886

namespace A008863

/-- `A219531(n+1)-A219531(n)` -/
def P522571837427178886.Spec : Prop :=
  ∀ n, P522571837427178886.a n = A008863 n

end A008863

/-! ## A008863.P8290293543056824382

`Δ[Δ[A219615(n)]]`
-/

namespace A008863.P8290293543056824382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219615 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008863.P8290293543056824382

namespace A008863

/-- `Δ[Δ[A219615(n)]]` -/
def P8290293543056824382.Spec : Prop :=
  ∀ n, P8290293543056824382.a n = A008863 n

end A008863

/-! ## A008863.P15541233599445468511

`Δ[Δ[Δ[A219676(n)]]]`
-/

namespace A008863.P15541233599445468511
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219676 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008863.P15541233599445468511

namespace A008863

/-- `Δ[Δ[Δ[A219676(n)]]]` -/
def P15541233599445468511.Spec : Prop :=
  ∀ n, P15541233599445468511.a n = A008863 n

end A008863

/-!
# A008864: a(n) = prime(n) + 1.

The programs for A008864, the canonical program `A008864.P9177617808325052279` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008864 has offset 1).

The definition of A008864 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)+1` (program `A008864.P9177617808325052279`, by `A008864.P9177617808325052279.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008864.P17060157803529490397

`1+A000040(n+1)`
-/

namespace A008864.P17060157803529490397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000040 (n + 1)

end

end A008864.P17060157803529490397

namespace A008864

/-- `1+A000040(n+1)` -/
def P17060157803529490397.Spec : Prop :=
  ∀ n, P17060157803529490397.a n = A008864 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17060157803529490397.correct : P17060157803529490397.Spec := by
  intro n
  simp only [A008864, Nat.add_sub_cancel, A008864.P17060157803529490397.a, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A008864

/-! ## A008864.P9177617808325052279

`A000040(n+1)+1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008864

/-- `A000040(n+1)+1` -/
def P9177617808325052279.Spec : Prop :=
  ∀ n, P9177617808325052279.a n = A008864 (n + 1)

theorem P9177617808325052279.correct : P9177617808325052279.Spec := by
  intro n
  simp only [A008864, Nat.add_sub_cancel]

end A008864

/-! ## A008864.P9878748949939227155

`A084920(n+1)/A006093(n+1)`
-/

namespace A008864.P9878748949939227155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084920 (n + 1) : ℚ) / (A006093 (n + 1) : ℚ)

end

end A008864.P9878748949939227155

namespace A008864

/-- `A084920(n+1)/A006093(n+1)` -/
def P9878748949939227155.Spec : Prop :=
  ∀ n, P9878748949939227155.a n = (A008864 (n + 1) : ℚ)

end A008864

/-! ## A008864.P5597265425072839771

`A000203(A000040(n+1))`
-/

namespace A008864.P5597265425072839771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000040 (n + 1)).toNat

end

end A008864.P5597265425072839771

namespace A008864

/-- `A000203(A000040(n+1))` -/
def P5597265425072839771.Spec : Prop :=
  ∀ n, P5597265425072839771.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P17168908081215358803

`p?[round(8*n/7)]+1`
-/

namespace A008864.P17168908081215358803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A008864.P17168908081215358803

namespace A008864

/-- `p?[round(8*n/7)]+1` -/
def P17168908081215358803.Spec : Prop :=
  ∀ n, P17168908081215358803.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P1287846707983652242

`A028815(n+1)`
-/

namespace A008864.P1287846707983652242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 (n + 1)

end

end A008864.P1287846707983652242

namespace A008864

/-- `A028815(n+1)` -/
def P1287846707983652242.Spec : Prop :=
  ∀ n, P1287846707983652242.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P4291731188115860555

`sqrt(A110833(n+1))`
-/

namespace A008864.P4291731188115860555
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A110833 (n + 1) : ℝ)

end

end A008864.P4291731188115860555

namespace A008864

/-- `sqrt(A110833(n+1))` -/
def P4291731188115860555.Spec : Prop :=
  ∀ n, P4291731188115860555.a n = (A008864 (n + 1) : ℝ)

end A008864

/-! ## A008864.P4005521965224977404

`∑[A125266(n+1)]`
-/

namespace A008864.P4005521965224977404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008864.P4005521965224977404

namespace A008864

/-- `∑[A125266(n+1)]` -/
def P4005521965224977404.Spec : Prop :=
  ∀ n, P4005521965224977404.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P10911329155944293935

`Δ[A007504(n)]+1`
-/

namespace A008864.P10911329155944293935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A008864.P10911329155944293935

namespace A008864

/-- `Δ[A007504(n)]+1` -/
def P10911329155944293935.Spec : Prop :=
  ∀ n, P10911329155944293935.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P6626642004277994724

`∑[A075526(n)]+2`
-/

namespace A008864.P6626642004277994724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A008864.P6626642004277994724

namespace A008864

/-- `∑[A075526(n)]+2` -/
def P6626642004277994724.Spec : Prop :=
  ∀ n, P6626642004277994724.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P14494446275992224902

`A006093(n+1)+2`
-/

namespace A008864.P14494446275992224902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 2

end

end A008864.P14494446275992224902

namespace A008864

/-- `A006093(n+1)+2` -/
def P14494446275992224902.Spec : Prop :=
  ∀ n, P14494446275992224902.a n = A008864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14494446275992224902.correct : P14494446275992224902.Spec := by
  intro n
  simp only [A008864, Nat.add_sub_cancel, A008864.P14494446275992224902.a, A008864.P9177617808325052279.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008864

/-! ## A008864.P14594211468501474640

`3+A040976(n+1)`
-/

namespace A008864.P14594211468501474640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 + A040976 (n + 1)

end

end A008864.P14594211468501474640

namespace A008864

/-- `3+A040976(n+1)` -/
def P14594211468501474640.Spec : Prop :=
  ∀ n, P14594211468501474640.a n = A008864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14594211468501474640.correct : P14594211468501474640.Spec := by
  intro n
  simp only [A008864, Nat.add_sub_cancel, A008864.P14594211468501474640.a, A008864.P9177617808325052279.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008864

/-! ## A008864.P8363572354527229650

`A014688(n+1)-n`
-/

namespace A008864.P8363572354527229650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) - (n : ℤ)

end

end A008864.P8363572354527229650

namespace A008864

/-- `A014688(n+1)-n` -/
def P8363572354527229650.Spec : Prop :=
  ∀ n, P8363572354527229650.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P11807317851636846659

`sqrt(A005722(n+1))+2`
-/

namespace A008864.P11807317851636846659
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A005722 (n + 1) : ℝ) + 2

end

end A008864.P11807317851636846659

namespace A008864

/-- `sqrt(A005722(n+1))+2` -/
def P11807317851636846659.Spec : Prop :=
  ∀ n, P11807317851636846659.a n = (A008864 (n + 1) : ℝ)

end A008864

/-! ## A008864.P2500400036924478866

`∑[A054541(n+1)]+1`
-/

namespace A008864.P2500400036924478866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A008864.P2500400036924478866

namespace A008864

/-- `∑[A054541(n+1)]+1` -/
def P2500400036924478866.Spec : Prop :=
  ∀ n, P2500400036924478866.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P12242344905243057410

`∑[A230847(n+1)]-n`
-/

namespace A008864.P12242344905243057410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230847 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A008864.P12242344905243057410

namespace A008864

/-- `∑[A230847(n+1)]-n` -/
def P12242344905243057410.Spec : Prop :=
  ∀ n, P12242344905243057410.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P11144461273084949626

`a(n-1)+A001223(n)` with `a(0)=3`
-/

namespace A008864.P11144461273084949626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + A001223 n

end

end A008864.P11144461273084949626

namespace A008864

/-- `a(n-1)+A001223(n)` -/
def P11144461273084949626.Spec : Prop :=
  ∀ n, P11144461273084949626.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P2085476714350246513

`∑{d}[A000040(2*n-(n-1)), #]`
-/

namespace A008864.P2085476714350246513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A008864.P2085476714350246513

namespace A008864

/-- `∑{d}[A000040(2*n-(n-1)), #]` -/
def P2085476714350246513.Spec : Prop :=
  ∀ n, (P2085476714350246513.a n : ℤ) = A008864 (n + 1)

end A008864

/-! ## A008864.P10987984762613676985

`1-Δ[a(n-1)-A000040(n)]` with `a(0)=0`
-/

namespace A008864.P10987984762613676985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - A000040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A008864.P10987984762613676985

namespace A008864

/-- `1-Δ[a(n-1)-A000040(n)]` -/
def P10987984762613676985.Spec : Prop :=
  ∀ n, P10987984762613676985.a n = A008864 (n + 1)

end A008864

/-! ## A008864.P4072423119081410406

`A014686(n+1)+A010673(n)`
-/

namespace A008864.P4072423119081410406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014686 (n + 1) + A010673 n

end

end A008864.P4072423119081410406

namespace A008864

/-- `A014686(n+1)+A010673(n)` -/
def P4072423119081410406.Spec : Prop :=
  ∀ n, P4072423119081410406.a n = A008864 (n + 1)

end A008864

/-!
# A008865: a(n) = n^2 - 2.

The programs for A008865, the canonical program `A008865.P16699731729816255732` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008865 has offset 1).

The definition of A008865 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)²-2` (program `A008865.P16699731729816255732`, by `A008865.P16699731729816255732.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A008865.P16699731729816255732

`(n+1)²-2`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008865

/-- `(n+1)²-2` -/
def P16699731729816255732.Spec : Prop :=
  ∀ n, P16699731729816255732.a n = A008865 (n + 1)

theorem P16699731729816255732.correct : P16699731729816255732.Spec := by
  intro n
  simp only [A008865, Nat.add_sub_cancel]

end A008865

/-! ## A008865.P16334483126581673160

`ogf((-1+5x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A008865.P16334483126581673160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 5, -2] [1, -3, 3, -1] n

end

end A008865.P16334483126581673160

namespace A008865

/-- `ogf((-1+5x-2x^2)/(1-3x+3x^2-x^3))` -/
def P16334483126581673160.Spec : Prop :=
  ∀ n, P16334483126581673160.a n = A008865 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16334483126581673160.correct : P16334483126581673160.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008865, Nat.add_sub_cancel, A008865.P16334483126581673160.a, A008865.P16699731729816255732.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A008865

/-! ## A008865.P10211369907684822837

`a(n-1)+2*(n+1)-1` with `a(0)=-1`
-/

namespace A008865.P10211369907684822837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  a (n - 1) + (2 * (n + 1) : ℤ) - 1

end

end A008865.P10211369907684822837

namespace A008865

/-- `a(n-1)+2*(n+1)-1` -/
def P10211369907684822837.Spec : Prop :=
  ∀ n, P10211369907684822837.a n = A008865 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P10211369907684822837.correct : P10211369907684822837.Spec := by
  intro n
  induction n with
  | zero => simp [A008865, A008865.P10211369907684822837.a, A008865.P16699731729816255732.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A008865, Nat.add_sub_cancel, A008865.P10211369907684822837.a, A008865.P16699731729816255732.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A008865

/-! ## A008865.P13335565910985934751

`record[(1-n)²-2]`
-/

namespace A008865.P13335565910985934751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008865.P13335565910985934751

namespace A008865

/-- `record[(1-n)²-2]` -/
def P13335565910985934751.Spec : Prop :=
  ∀ n, P13335565910985934751.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P4923788614534378041

`xor(-(n*(2+n)), -1)`
-/

namespace A008865.P4923788614534378041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(n * (2 + n) : ℤ)) (-1)

end

end A008865.P4923788614534378041

namespace A008865

/-- `xor(-(n*(2+n)), -1)` -/
def P4923788614534378041.Spec : Prop :=
  ∀ n, P4923788614534378041.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P6974454023573929136

`Δ[and(∑[n²-2], -1)]`
-/

namespace A008865.P6974454023573929136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f2 j) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008865.P6974454023573929136

namespace A008865

/-- `Δ[and(∑[n²-2], -1)]` -/
def P6974454023573929136.Spec : Prop :=
  ∀ n, P6974454023573929136.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P158753267886681792

`or(2, (1+n)^2-2)`
-/

namespace A008865.P158753267886681792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (((1 + n) ^ 2 : ℤ) - 2)

end

end A008865.P158753267886681792

namespace A008865

/-- `or(2, (1+n)^2-2)` -/
def P158753267886681792.Spec : Prop :=
  ∀ n, P158753267886681792.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P8511283199791445917

`ceil(n/acot(n+2)-ϕ)`
-/

namespace A008865.P8511283199791445917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / SequenceMachineLib.acot (n + 2 : ℝ) - Real.goldenRatio⌉

end

end A008865.P8511283199791445917

namespace A008865

/-- `ceil(n/acot(n+2)-ϕ)` -/
def P8511283199791445917.Spec : Prop :=
  ∀ n, P8511283199791445917.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P6333284748528300339

`∑[a(n-1)+2]` with `a(0)=-1, a(1)=3`
-/

namespace A008865.P6333284748528300339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008865.P6333284748528300339

namespace A008865

/-- `∑[a(n-1)+2]` -/
def P6333284748528300339.Spec : Prop :=
  ∀ n, P6333284748528300339.a n = A008865 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6333284748528300339.correct : P6333284748528300339.Spec := by
  sequence_tactic Tactics.keepers_merged [A008865] [A008865.P6333284748528300339.f1, A008865.P6333284748528300339.a, A008865.P16699731729816255732.a] []

end A008865

/-! ## A008865.P12305081903309741529

`-(xor(-1, (n+1)²)+3)`
-/

namespace A008865.P12305081903309741529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Int.xor (-1) ((n + 1) ^ 2 : ℤ) + 3)

end

end A008865.P12305081903309741529

namespace A008865

/-- `-(xor(-1, (n+1)²)+3)` -/
def P12305081903309741529.Spec : Prop :=
  ∀ n, P12305081903309741529.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P4541750484023979670

`Δ[∑[n²]-lcm(2, 2*n)]`
-/

namespace A008865.P4541750484023979670
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (Nat.lcm 2 (2 * n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008865.P4541750484023979670

namespace A008865

/-- `Δ[∑[n²]-lcm(2, 2*n)]` -/
def P4541750484023979670.Spec : Prop :=
  ∀ n, P4541750484023979670.a n = A008865 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4541750484023979670.correct : P4541750484023979670.Spec := by
  sequence_tactic Tactics.offset_window_closers [A008865] [A008865.P4541750484023979670.f2, A008865.P4541750484023979670.f1, A008865.P4541750484023979670.a, A008865.P16699731729816255732.a] []

end A008865

/-! ## A008865.P12582076050349557227

`ceil(lcm(n, n+1)-ϕ+n)`
-/

namespace A008865.P12582076050349557227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lcm n (n + 1) : ℝ) - Real.goldenRatio + (n : ℝ)⌉

end

end A008865.P12582076050349557227

namespace A008865

/-- `ceil(lcm(n, n+1)-ϕ+n)` -/
def P12582076050349557227.Spec : Prop :=
  ∀ n, P12582076050349557227.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P15003842757378602159

`a(n-2)+4*n` with `a(0)=-1, a(1)=2`
-/

namespace A008865.P15003842757378602159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n a =>
  a (n - 2) + (4 * n : ℤ)

end

end A008865.P15003842757378602159

namespace A008865

/-- `a(n-2)+4*n` -/
def P15003842757378602159.Spec : Prop :=
  ∀ n, P15003842757378602159.a n = A008865 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15003842757378602159.correct : P15003842757378602159.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A008865, Nat.add_sub_cancel, A008865.P15003842757378602159.a, A008865.P16699731729816255732.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A008865, Nat.add_sub_cancel, A008865.P15003842757378602159.a, A008865.P16699731729816255732.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A008865

/-! ## A008865.P4627675804519297021

`Δ[a(n-1)-(2-n²)]` with `a(0)=0`
-/

namespace A008865.P4627675804519297021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - (2 - (n ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A008865.P4627675804519297021

namespace A008865

/-- `Δ[a(n-1)-(2-n²)]` -/
def P4627675804519297021.Spec : Prop :=
  ∀ n, P4627675804519297021.a n = A008865 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4627675804519297021.correct : P4627675804519297021.Spec := by
  sequence_tactic Tactics.keepers_merged [A008865] [A008865.P4627675804519297021.f1, A008865.P4627675804519297021.a, A008865.P16699731729816255732.a] []

end A008865

/-! ## A008865.P18043908680655525143

`floor(C(n+2, 2)+∑[n]-ϕ)`
-/

namespace A008865.P18043908680655525143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 2) 2 : ℝ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) - Real.goldenRatio)⌋

end

end A008865.P18043908680655525143

namespace A008865

/-- `floor(C(n+2, 2)+∑[n]-ϕ)` -/
def P18043908680655525143.Spec : Prop :=
  ∀ n, P18043908680655525143.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P10988758680339976609

`ceil(n*(n+2)-atan(n+2))`
-/

namespace A008865.P10988758680339976609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (n + 2) : ℝ) - Real.arctan (n + 2 : ℝ)⌉

end

end A008865.P10988758680339976609

namespace A008865

/-- `ceil(n*(n+2)-atan(n+2))` -/
def P10988758680339976609.Spec : Prop :=
  ∀ n, P10988758680339976609.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P12849023215856703822

`floor((n+1)*(n+1-acot(n)))`
-/

namespace A008865.P12849023215856703822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * ((n + 1 : ℝ) - SequenceMachineLib.acot (n : ℝ))⌋

end

end A008865.P12849023215856703822

namespace A008865

/-- `floor((n+1)*(n+1-acot(n)))` -/
def P12849023215856703822.Spec : Prop :=
  ∀ n, P12849023215856703822.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P5301801478674878090

`floor((n+1)/acot(n+1)-ϕ)`
-/

namespace A008865.P5301801478674878090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / SequenceMachineLib.acot (n + 1 : ℝ) - Real.goldenRatio⌋

end

end A008865.P5301801478674878090

namespace A008865

/-- `floor((n+1)/acot(n+1)-ϕ)` -/
def P5301801478674878090.Spec : Prop :=
  ∀ n, P5301801478674878090.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P17453410832538867807

`ceil((n+2)*(n-acot(n+1)))`
-/

namespace A008865.P17453410832538867807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 2 : ℝ) * ((n : ℝ) - SequenceMachineLib.acot (n + 1 : ℝ))⌉

end

end A008865.P17453410832538867807

namespace A008865

/-- `ceil((n+2)*(n-acot(n+1)))` -/
def P17453410832538867807.Spec : Prop :=
  ∀ n, P17453410832538867807.a n = A008865 (n + 1)

end A008865

/-! ## A008865.P4596267364162568687

`round(n/acot(n+1)+n-1)`
-/

namespace A008865.P4596267364162568687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) / SequenceMachineLib.acot (n + 1 : ℝ) + ((n : ℤ) - 1 : ℝ))

end

end A008865.P4596267364162568687

namespace A008865

/-- `round(n/acot(n+1)+n-1)` -/
def P4596267364162568687.Spec : Prop :=
  ∀ n, P4596267364162568687.a n = A008865 (n + 1)

end A008865

/-!
# A008866: Prime(A052928(n+1)) + (-1)^n* prime(A109613(n)).

The programs for A008866, the canonical program `A008866.P5966189434648982322` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008866 has offset 1).

The definition of A008866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008866.P5412257634817329547

`A000040(2*ceil((n+1)/2))+(-1)^(n+1)*A000040(2*floor((n+1)/2)+1)`
-/

namespace A008866.P5412257634817329547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * ⌈(n + 1 : ℚ) / 2⌉).toNat + (-1) ^ (n + 1) * A000040 (2 * ⌊(n + 1 : ℚ) / 2⌋ + 1).toNat

end

end A008866.P5412257634817329547

namespace A008866

/-- `A000040(2*ceil((n+1)/2))+(-1)^(n+1)*A000040(2*floor((n+1)/2)+1)` -/
def P5412257634817329547.Spec : Prop :=
  ∀ n, P5412257634817329547.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P5966189434648982322

`A000040(A052928(n+2))+(-1)^(n+1)*A000040(A109613(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008866

/-- `A000040(A052928(n+2))+(-1)^(n+1)*A000040(A109613(n+1))` -/
def P5966189434648982322.Spec : Prop :=
  ∀ n, P5966189434648982322.a n = A008866 (n + 1)

theorem P5966189434648982322.correct : P5966189434648982322.Spec := by
  intro n
  simp only [A008866, Nat.add_sub_cancel]

end A008866

/-! ## A008866.P1588034489108184244

`A273960(n+1)+A065091(n+1)`
-/

namespace A008866.P1588034489108184244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + A065091 (n + 1)

end

end A008866.P1588034489108184244

namespace A008866

/-- `A273960(n+1)+A065091(n+1)` -/
def P1588034489108184244.Spec : Prop :=
  ∀ n, P1588034489108184244.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P3163912802425900257

`A001043(n+1)%A107621(n+1)`
-/

namespace A008866.P3163912802425900257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001043 (n + 1)) (A107621 (n + 1))

end

end A008866.P3163912802425900257

namespace A008866

/-- `A001043(n+1)%A107621(n+1)` -/
def P3163912802425900257.Spec : Prop :=
  ∀ n, P3163912802425900257.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P4408357711958235069

`abs(Δ[(1-and(2, n))*A000040(n+1)])`
-/

namespace A008866.P4408357711958235069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.land 2 n : ℤ)) * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A008866.P4408357711958235069

namespace A008866

/-- `abs(Δ[(1-and(2, n))*A000040(n+1)])` -/
def P4408357711958235069.Spec : Prop :=
  ∀ n, P4408357711958235069.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P15951134918660977568

`A273960(n+1)+A000040(n+2)`
-/

namespace A008866.P15951134918660977568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + A000040 (n + 2)

end

end A008866.P15951134918660977568

namespace A008866

/-- `A273960(n+1)+A000040(n+2)` -/
def P15951134918660977568.Spec : Prop :=
  ∀ n, P15951134918660977568.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P10266500951797177980

`A273960(n+1)+A006005(n+2)`
-/

namespace A008866.P10266500951797177980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + A006005 (n + 2)

end

end A008866.P10266500951797177980

namespace A008866

/-- `A273960(n+1)+A006005(n+2)` -/
def P10266500951797177980.Spec : Prop :=
  ∀ n, P10266500951797177980.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P10240446735799275388

`abs(A182986(n+2)-A273960(n+2))`
-/

namespace A008866.P10240446735799275388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A182986 (n + 2) - A273960 (n + 2)|

end

end A008866.P10240446735799275388

namespace A008866

/-- `abs(A182986(n+2)-A273960(n+2))` -/
def P10240446735799275388.Spec : Prop :=
  ∀ n, P10240446735799275388.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P16353291401330170555

`A273960(n+1)+A033999(n)*A273960(n+2)`
-/

namespace A008866.P16353291401330170555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + A033999 n * A273960 (n + 2)

end

end A008866.P16353291401330170555

namespace A008866

/-- `A273960(n+1)+A033999(n)*A273960(n+2)` -/
def P16353291401330170555.Spec : Prop :=
  ∀ n, P16353291401330170555.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P6714583982892539318

`A000040(n+2)-A000040(n+1)*A033999(n)`
-/

namespace A008866.P6714583982892539318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A000040 (n + 1) * A033999 n

end

end A008866.P6714583982892539318

namespace A008866

/-- `A000040(n+2)-A000040(n+1)*A033999(n)` -/
def P6714583982892539318.Spec : Prop :=
  ∀ n, P6714583982892539318.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P7778666774838811387

`A000040(n+2)+A000040(n+1)/A033999(n+1)`
-/

namespace A008866.P7778666774838811387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 2) : ℚ) + (A000040 (n + 1) : ℚ) / (A033999 (n + 1) : ℚ)

end

end A008866.P7778666774838811387

namespace A008866

/-- `A000040(n+2)+A000040(n+1)/A033999(n+1)` -/
def P7778666774838811387.Spec : Prop :=
  ∀ n, P7778666774838811387.a n = (A008866 (n + 1) : ℚ)

end A008866

/-! ## A008866.P6826396487740629397

`A273960(n+1)-A273960(n+2)/A033999(n+1)`
-/

namespace A008866.P6826396487740629397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A273960 (n + 1) : ℚ) - (A273960 (n + 2) : ℚ) / (A033999 (n + 1) : ℚ)

end

end A008866.P6826396487740629397

namespace A008866

/-- `A273960(n+1)-A273960(n+2)/A033999(n+1)` -/
def P6826396487740629397.Spec : Prop :=
  ∀ n, P6826396487740629397.a n = (A008866 (n + 1) : ℚ)

end A008866

/-! ## A008866.P15121014639312006051

`A273960(n+1)+p?[A061345(n)]`
-/

namespace A008866.P15121014639312006051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A008866.P15121014639312006051

namespace A008866

/-- `A273960(n+1)+p?[A061345(n)]` -/
def P15121014639312006051.Spec : Prop :=
  ∀ n, P15121014639312006051.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P11498367889789466857

`A273960(n+1)+record[A000705(n+2)]`
-/

namespace A008866.P11498367889789466857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000705 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A008866.P11498367889789466857

namespace A008866

/-- `A273960(n+1)+record[A000705(n+2)]` -/
def P11498367889789466857.Spec : Prop :=
  ∀ n, P11498367889789466857.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P5427147327756069531

`Δ[A061802(n)]%A000040(A165998(n))`
-/

namespace A008866.P5427147327756069531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061802 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000040 (A165998 n).toNat)

end

end A008866.P5427147327756069531

namespace A008866

/-- `Δ[A061802(n)]%A000040(A165998(n))` -/
def P5427147327756069531.Spec : Prop :=
  ∀ n, P5427147327756069531.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P519626140128878074

`A001043(n+1)%A000040(A165998(n))`
-/

namespace A008866.P519626140128878074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001043 (n + 1)) (A000040 (A165998 n).toNat)

end

end A008866.P519626140128878074

namespace A008866

/-- `A001043(n+1)%A000040(A165998(n))` -/
def P519626140128878074.Spec : Prop :=
  ∀ n, P519626140128878074.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P15217126697099606140

`A273960(n+1)+p?[A004273(n)]`
-/

namespace A008866.P15217126697099606140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A008866.P15217126697099606140

namespace A008866

/-- `A273960(n+1)+p?[A004273(n)]` -/
def P15217126697099606140.Spec : Prop :=
  ∀ n, P15217126697099606140.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P1579292808664573502

`A273960(n+1)+p?[A005408(n)]`
-/

namespace A008866.P1579292808664573502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A008866.P1579292808664573502

namespace A008866

/-- `A273960(n+1)+p?[A005408(n)]` -/
def P1579292808664573502.Spec : Prop :=
  ∀ n, P1579292808664573502.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P371745144717743545

`abs(p?[A057717(n)]-A273960(n+2))`
-/

namespace A008866.P371745144717743545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057717 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A273960 (n + 2)|

end

end A008866.P371745144717743545

namespace A008866

/-- `abs(p?[A057717(n)]-A273960(n+2))` -/
def P371745144717743545.Spec : Prop :=
  ∀ n, P371745144717743545.a n = A008866 (n + 1)

end A008866

/-! ## A008866.P14614824365559923017

`A273960(n+1)+p?[A022998(n)]`
-/

namespace A008866.P14614824365559923017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A008866.P14614824365559923017

namespace A008866

/-- `A273960(n+1)+p?[A022998(n)]` -/
def P14614824365559923017.Spec : Prop :=
  ∀ n, P14614824365559923017.a n = A008866 (n + 1)

end A008866

/-!
# A008867: Triangle of truncated triangular numbers: k-th term in n-th row is number of dots in hexagon of sides k, n-k, k, n-k, k, n-k.

The programs for A008867, the canonical program `A008867.P9313319048555575930` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008867 has offset 2).

The definition of A008867 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008867.P12942714327727897982

`∑[fp[∑[n]]²-2*n]`
-/

namespace A008867.P12942714327727897982
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f2 j) 0 ^ 2 : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008867.P12942714327727897982

namespace A008867

/-- `∑[fp[∑[n]]²-2*n]` -/
def P12942714327727897982.Spec : Prop :=
  ∀ n, P12942714327727897982.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P16325617730885546056

`∑[1-Δ[T(n-1,k)-col(n)]]` with `a(0)=0`
-/

namespace A008867.P16325617730885546056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  SequenceMachineLib.triUp f2 n - (SequenceMachineLib.triCol n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008867.P16325617730885546056

namespace A008867

/-- `∑[1-Δ[T(n-1,k)-col(n)]]` -/
def P16325617730885546056.Spec : Prop :=
  ∀ n, P16325617730885546056.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P5777706309676914961

`∑[∑[char[∑[n]]]²-2*n]`
-/

namespace A008867.P5777706309676914961
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008867.P5777706309676914961

namespace A008867

/-- `∑[∑[char[∑[n]]]²-2*n]` -/
def P5777706309676914961.Spec : Prop :=
  ∀ n, P5777706309676914961.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P10323162564556664391

`col(∑[eq[1, -or(-T(n-2,k), T(n-1,k-1))]])` with `a(0)=-1`
-/

namespace A008867.P10323162564556664391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f3 =>
  -Int.lor (-SequenceMachineLib.triUp2 f3 n) (SequenceMachineLib.triUpLeft f3 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A008867.P10323162564556664391

namespace A008867

/-- `col(∑[eq[1, -or(-T(n-2,k), T(n-1,k-1))]])` -/
def P10323162564556664391.Spec : Prop :=
  ∀ n, (P10323162564556664391.a n : ℤ) = A008867 (n + 2)

end A008867

/-! ## A008867.P9730614172863134026

`∑[(row(n)+1)²]-(n²+n)`
-/

namespace A008867.P9730614172863134026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n ^ 2 + n : ℤ)

end

end A008867.P9730614172863134026

namespace A008867

/-- `∑[(row(n)+1)²]-(n²+n)` -/
def P9730614172863134026.Spec : Prop :=
  ∀ n, P9730614172863134026.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P3138821923254822309

`abs(∑[2*col(n)-(row(n)+1)])`
-/

namespace A008867.P3138821923254822309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A008867.P3138821923254822309

namespace A008867

/-- `abs(∑[2*col(n)-(row(n)+1)])` -/
def P3138821923254822309.Spec : Prop :=
  ∀ n, P3138821923254822309.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P4805030723737034140

`∑[row(n)-2*col(n)]+1+n`
-/

namespace A008867.P4805030723737034140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 + n : ℤ)

end

end A008867.P4805030723737034140

namespace A008867

/-- `∑[row(n)-2*col(n)]+1+n` -/
def P4805030723737034140.Spec : Prop :=
  ∀ n, P4805030723737034140.a n = A008867 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4805030723737034140.correct : P4805030723737034140.Spec := by
  intro n
  simp only [A008867, Nat.add_sub_cancel, A008867.P4805030723737034140.f1, A008867.P4805030723737034140.a, A008867.P9313319048555575930.f1, A008867.P9313319048555575930.a, A114327, A114327.P12930942860764139837.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A008867

/-! ## A008867.P9164125369314562799

`∑[∑[char[∑[n]]]²]%(n+1)+1+n`
-/

namespace A008867.P9164125369314562799
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) + 1 + n

end

end A008867.P9164125369314562799

namespace A008867

/-- `∑[∑[char[∑[n]]]²]%(n+1)+1+n` -/
def P9164125369314562799.Spec : Prop :=
  ∀ n, (P9164125369314562799.a n : ℤ) = A008867 (n + 2)

end A008867

/-! ## A008867.P14622974785247888754

`∑[char[∑[n]]]²-n-(n-a(n-1))` with `a(0)=1`
-/

namespace A008867.P14622974785247888754
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - ((n : ℤ) - a (n - 1))

end

end A008867.P14622974785247888754

namespace A008867

/-- `∑[char[∑[n]]]²-n-(n-a(n-1))` -/
def P14622974785247888754.Spec : Prop :=
  ∀ n, P14622974785247888754.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P9682316242751738728

`A077028(comp[∑[n]])+n`
-/

namespace A008867.P9682316242751738728
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + (n : ℤ)

end

end A008867.P9682316242751738728

namespace A008867

/-- `A077028(comp[∑[n]])+n` -/
def P9682316242751738728.Spec : Prop :=
  ∀ n, P9682316242751738728.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P9313319048555575930

`∑[A114327(n)]+1+n`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008867

/-- `∑[A114327(n)]+1+n` -/
def P9313319048555575930.Spec : Prop :=
  ∀ n, P9313319048555575930.a n = A008867 (n + 2)

theorem P9313319048555575930.correct : P9313319048555575930.Spec := by
  intro n
  simp only [A008867, Nat.add_sub_cancel]

end A008867

/-! ## A008867.P5329876967273663319

`n+1+A094053(1+n)`
-/

namespace A008867.P5329876967273663319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A094053 (1 + n)

end

end A008867.P5329876967273663319

namespace A008867

/-- `n+1+A094053(1+n)` -/
def P5329876967273663319.Spec : Prop :=
  ∀ n, P5329876967273663319.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P15036264427801472094

`∑[A265129(n+1)]-(n+1)²`
-/

namespace A008867.P15036264427801472094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A008867.P15036264427801472094

namespace A008867

/-- `∑[A265129(n+1)]-(n+1)²` -/
def P15036264427801472094.Spec : Prop :=
  ∀ n, P15036264427801472094.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P5853032474538552591

`A128139(n)+A061579(n)`
-/

namespace A008867.P5853032474538552591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128139 n + A061579 n

end

end A008867.P5853032474538552591

namespace A008867

/-- `A128139(n)+A061579(n)` -/
def P5853032474538552591.Spec : Prop :=
  ∀ n, P5853032474538552591.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P14076747293137711699

`A271668(n)+A087401(n)`
-/

namespace A008867.P14076747293137711699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271668 n + A087401 n

end

end A008867.P14076747293137711699

namespace A008867

/-- `A271668(n)+A087401(n)` -/
def P14076747293137711699.Spec : Prop :=
  ∀ n, P14076747293137711699.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P17243051964954810281

`A057944(n)+A003991(n+1)`
-/

namespace A008867.P17243051964954810281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057944 n + A003991 (n + 1)

end

end A008867.P17243051964954810281

namespace A008867

/-- `A057944(n)+A003991(n+1)` -/
def P17243051964954810281.Spec : Prop :=
  ∀ n, P17243051964954810281.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P15955811478690567605

`A057944(n)+A059036(n)+1`
-/

namespace A008867.P15955811478690567605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057944 n + (A059036 n + 1)

end

end A008867.P15955811478690567605

namespace A008867

/-- `A057944(n)+A059036(n)+1` -/
def P15955811478690567605.Spec : Prop :=
  ∀ n, P15955811478690567605.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P13747117103537576593

`A127739(n+1)+A004247(n)`
-/

namespace A008867.P13747117103537576593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127739 (n + 1) + A004247 n

end

end A008867.P13747117103537576593

namespace A008867

/-- `A127739(n+1)+A004247(n)` -/
def P13747117103537576593.Spec : Prop :=
  ∀ n, P13747117103537576593.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P12471030813683748662

`A141419(n+1)+A049780(n)`
-/

namespace A008867.P12471030813683748662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141419 (n + 1) + A049780 n

end

end A008867.P12471030813683748662

namespace A008867

/-- `A141419(n+1)+A049780(n)` -/
def P12471030813683748662.Spec : Prop :=
  ∀ n, P12471030813683748662.a n = A008867 (n + 2)

end A008867

/-! ## A008867.P3496028472793683265

`A127738(n+1)+A083920(n)`
-/

namespace A008867.P3496028472793683265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127738 (n + 1) + A083920 n

end

end A008867.P3496028472793683265

namespace A008867

/-- `A127738(n+1)+A083920(n)` -/
def P3496028472793683265.Spec : Prop :=
  ∀ n, P3496028472793683265.a n = A008867 (n + 2)

end A008867

/-!
# A008873: 3x+1 sequence starting at 97.

The programs for A008873, the canonical program `A008873.P1671193655373844113` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008873 has offset 0).

The definition of A008873 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008873.P1671193655373844113

`A006370(a(n-1))` with `a(0)=97`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008873

/-- `A006370(a(n-1))` -/
def P1671193655373844113.Spec : Prop :=
  ∀ n, P1671193655373844113.a n = A008873 n

theorem P1671193655373844113.correct : P1671193655373844113.Spec := by
  intro n
  simp only [A008873]

end A008873

/-!
# A008874: 3x+1 sequence starting at 63.

The programs for A008874, the canonical program `A008874.P8003952070289375166` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008874 has offset 0).

The definition of A008874 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008874.P8003952070289375166

`A006370(a(n-1))` with `a(0)=63`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008874

/-- `A006370(a(n-1))` -/
def P8003952070289375166.Spec : Prop :=
  ∀ n, P8003952070289375166.a n = A008874 n

theorem P8003952070289375166.correct : P8003952070289375166.Spec := by
  intro n
  simp only [A008874]

end A008874

/-!
# A008875: 3x+1 sequence starting at 95.

The programs for A008875, the canonical program `A008875.P10416676355482975149` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008875 has offset 0).

The definition of A008875 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008874, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A008875.P10416676355482975149

`A008874(n+2)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A008875

/-- `A008874(n+2)` -/
def P10416676355482975149.Spec : Prop :=
  ∀ n, P10416676355482975149.a n = A008875 n

theorem P10416676355482975149.correct : P10416676355482975149.Spec := by
  intro n
  simp only [A008875]

end A008875

/-!
# A008876: 3x+1 sequence starting at 81.

The programs for A008876, the canonical program `A008876.P13558211394441204164` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008876 has offset 0).

The definition of A008876 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008876.P13558211394441204164

`ogf((81+244x+122x^2-20x^3-60x^4-30x^5-15x^6-161x^7-22x^8-11x^9+83x^10-17x^11+125x^12-26x^13-13x^14-140x^15-70x^16-35x^17-4x^18-2x^19-x^20-14x^21-7x^22)/(1-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008876

/-- `ogf((81+244x+122x^2-20x^3-60x^4-30x^5-15x^6-161x^7-22x^8-11x^9+83x^10-17x^11+125x^12-26x^13-13x^14-140x^15-70x^16-35x^17-4x^18-2x^19-x^20-14x^21-7x^22)/(1-x^3))` -/
def P13558211394441204164.Spec : Prop :=
  ∀ n, P13558211394441204164.a n = A008876 n

theorem P13558211394441204164.correct : P13558211394441204164.Spec := by
  intro n
  simp only [A008876]

end A008876

/-!
# A008877: 3x+1 sequence starting at 57.

The programs for A008877, the canonical program `A008877.P15527850574462886525` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008877 has offset 0).

The definition of A008877 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008877.P15527850574462886525

`A006370(a(n-1))` with `a(0)=57`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008877

/-- `A006370(a(n-1))` -/
def P15527850574462886525.Spec : Prop :=
  ∀ n, P15527850574462886525.a n = A008877 n

theorem P15527850574462886525.correct : P15527850574462886525.Spec := by
  intro n
  simp only [A008877]

end A008877

/-!
# A008878: 3x+1 sequence starting at 39.

The programs for A008878, the canonical program `A008878.P7526681278005354983` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008878 has offset 0).

The definition of A008878 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008878.P7526681278005354983

`A006370(a(n-1))` with `a(0)=39`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008878

/-- `A006370(a(n-1))` -/
def P7526681278005354983.Spec : Prop :=
  ∀ n, P7526681278005354983.a n = A008878 n

theorem P7526681278005354983.correct : P7526681278005354983.Spec := by
  intro n
  simp only [A008878]

end A008878

/-!
# A008879: 3x+1 sequence starting at 87.

The programs for A008879, the canonical program `A008879.P8474290159504392472` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008879 has offset 0).

The definition of A008879 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008879.P8474290159504392472

`A006370(a(n-1))` with `a(0)=87`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008879

/-- `A006370(a(n-1))` -/
def P8474290159504392472.Spec : Prop :=
  ∀ n, P8474290159504392472.a n = A008879 n

theorem P8474290159504392472.correct : P8474290159504392472.Spec := by
  intro n
  simp only [A008879]

end A008879

/-!
# A008880: 3x + 1 sequence starting at 33.

The programs for A008880, the canonical program `A008880.P11489506952217173467` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008880 has offset 0).

The definition of A008880 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008880.P11489506952217173467

`A006370(a(n-1))` with `a(0)=33`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008880

/-- `A006370(a(n-1))` -/
def P11489506952217173467.Spec : Prop :=
  ∀ n, P11489506952217173467.a n = A008880 n

theorem P11489506952217173467.correct : P11489506952217173467.Spec := by
  intro n
  simp only [A008880]

end A008880

/-!
# A008881: a(n) = Product_{j=0..5} floor((n+j)/6).

The programs for A008881, there is no canonical definition to state claims against.
-/

/-! ## A008881.P18059897985028731842

`A171181(A009641(n+2))`
-/

namespace A008881.P18059897985028731842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171181 (A009641 (n + 2)).toNat

end

end A008881.P18059897985028731842

/-! ## A008881.P16109931324770403039

`A126257(or(1, A009641(n+2)))`
-/

namespace A008881.P16109931324770403039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126257 (Int.lor 1 (A009641 (n + 2))).toNat

end

end A008881.P16109931324770403039

/-! ## A008881.P7535580364693750332

`A175126(A009641(n+2)%A125827(n+1))`
-/

namespace A008881.P7535580364693750332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (Int.tmod (A009641 (n + 2)) (A125827 (n + 1))).toNat

end

end A008881.P7535580364693750332

/-! ## A008881.P12102320147213044644

`A049107(2^n)-A275073(n)`
-/

namespace A008881.P12102320147213044644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049107 (2 ^ n) - A275073 n

end

end A008881.P12102320147213044644

/-!
# A008882: 3x+1 sequence starting at 99.

The programs for A008882, the canonical program `A008882.P9967260782044080548` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008882 has offset 0).

The definition of A008882 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008882.P9967260782044080548

`A006370(a(n-1))` with `a(0)=99`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008882

/-- `A006370(a(n-1))` -/
def P9967260782044080548.Spec : Prop :=
  ∀ n, P9967260782044080548.a n = A008882 n

theorem P9967260782044080548.correct : P9967260782044080548.Spec := by
  intro n
  simp only [A008882]

end A008882

/-!
# A008883: 3x+1 sequence starting at 51.

The programs for A008883, the canonical program `A008883.P8711540397018335679` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008883 has offset 0).

The definition of A008883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008883.P8711540397018335679

`A006370(a(n-1))` with `a(0)=51`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008883

/-- `A006370(a(n-1))` -/
def P8711540397018335679.Spec : Prop :=
  ∀ n, P8711540397018335679.a n = A008883 n

theorem P8711540397018335679.correct : P8711540397018335679.Spec := by
  intro n
  simp only [A008883]

end A008883

/-!
# A008884: 3x+1 sequence starting at 27: trajectory under iterations of the Collatz map A006370.

The programs for A008884, the canonical program `A008884.P3036512594241040887` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008884 has offset 0).

The definition of A008884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008884.P3036512594241040887

`A006370(a(n-1))` with `a(0)=27`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008884

/-- `A006370(a(n-1))` -/
def P3036512594241040887.Spec : Prop :=
  ∀ n, P3036512594241040887.a n = A008884 n

theorem P3036512594241040887.correct : P3036512594241040887.Spec := by
  intro n
  simp only [A008884]

end A008884

/-!
# A008885: Aliquot sequence starting at 30.

The programs for A008885, there is no canonical definition to state claims against.
-/

/-! ## A008885.P2566341262482467419

`A362440(2+n)`
-/

namespace A008885.P2566341262482467419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362440 (2 + n)

end

end A008885.P2566341262482467419

/-! ## A008885.P1380870140413512837

`A001065(A028310(a(n-1)))` with `a(0)=30`
-/

namespace A008885.P1380870140413512837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [30] fun n a =>
  A001065 (A028310 (a (n - 1)).toNat).toNat

end

end A008885.P1380870140413512837

/-! ## A008885.P13922476563725199901

`A143645(A298338(n+3))+A001065(a(n-1))` with `a(0)=30`
-/

namespace A008885.P13922476563725199901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [30] fun n a =>
  A143645 (A298338 (n + 3)).toNat + A001065 (a (n - 1)).toNat

end

end A008885.P13922476563725199901

/-! ## A008885.P11342578344675862580

`A143090(A298338(n+4))+A001065(a(n-1))` with `a(0)=30`
-/

namespace A008885.P11342578344675862580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [30] fun n a =>
  A143090 (A298338 (n + 4)).toNat + A001065 (a (n - 1)).toNat

end

end A008885.P11342578344675862580

/-! ## A008885.P17339674021126171364

`A143090(A008889(n))+A001065(a(n-1))` with `a(0)=30`
-/

namespace A008885.P17339674021126171364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [30] fun n a =>
  A143090 (A008889 n).toNat + A001065 (a (n - 1)).toNat

end

end A008885.P17339674021126171364

/-!
# A008886: Aliquot sequence starting at 42.

The programs for A008886, there is no canonical definition to state claims against.
-/

/-! ## A008886.P5906137645199241717

`A008885(n+1)`
-/

namespace A008886.P5906137645199241717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008885 (n + 1)

end

end A008886.P5906137645199241717

/-! ## A008886.P187298980512663105

`A362440(n+3)`
-/

namespace A008886.P187298980512663105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362440 (n + 3)

end

end A008886.P187298980512663105

/-! ## A008886.P18174469126120427556

`abs(Δ[-∑[A008885(n)]])`
-/

namespace A008886.P18174469126120427556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008885 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A008886.P18174469126120427556

/-! ## A008886.P3407194296099299482

`filter[A008885(n), A071023(#)]`
-/

namespace A008886.P3407194296099299482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008885 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A071023 (f1 j).toNat = 1) n)

end

end A008886.P3407194296099299482

/-! ## A008886.P1270878656150706663

`∑{d}[A008885(n), A051953(#)]`
-/

namespace A008886.P1270878656150706663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008885 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A051953 d

end

end A008886.P1270878656150706663

/-!
# A008887: Aliquot sequence starting at 60.

The programs for A008887, there is no canonical definition to state claims against.
-/

/-! ## A008887.P16609495367752931949

`A001065(A029940(a(n-1)+1))` with `a(0)=60`
-/

namespace A008887.P16609495367752931949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [60] fun n a =>
  A001065 (A029940 (a (n - 1) + 1).toNat).toNat

end

end A008887.P16609495367752931949

/-!
# A008888: Aliquot sequence starting at 138.

The programs for A008888, the canonical program `A008888.P18166674682599614551` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008888 has offset 0).

The definition of A008888 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008888.P18166674682599614551

`A001065(a(n-1))` with `a(0)=138`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A008888

/-- `A001065(a(n-1))` -/
def P18166674682599614551.Spec : Prop :=
  ∀ n, P18166674682599614551.a n = A008888 n

theorem P18166674682599614551.correct : P18166674682599614551.Spec := by
  intro n
  simp only [A008888]

end A008888

/-!
# A008889: Aliquot sequence starting at 150.

The programs for A008889, the canonical program `A008889.P2877282476747895501` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008889 has offset 0).

The definition of A008889 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008889.P2877282476747895501

`A008888(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A008889

/-- `A008888(n+1)` -/
def P2877282476747895501.Spec : Prop :=
  ∀ n, P2877282476747895501.a n = A008889 n

theorem P2877282476747895501.correct : P2877282476747895501.Spec := by
  intro n
  simp only [A008889]

end A008889

/-! ## A008889.P9818497994292653387

`A008888(n)-Δ[-A008888(n)]`
-/

namespace A008889.P9818497994292653387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A008888 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008888 n - (f1 (n + 1) - f1 n)

end

end A008889.P9818497994292653387

namespace A008889

/-- `A008888(n)-Δ[-A008888(n)]` -/
def P9818497994292653387.Spec : Prop :=
  ∀ n, P9818497994292653387.a n = A008889 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9818497994292653387.correct : P9818497994292653387.Spec := by
  intro n
  simp only [A008889, Nat.add_sub_cancel, A008889.P9818497994292653387.f1, A008889.P9818497994292653387.a, A008889.P2877282476747895501.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A008889

/-! ## A008889.P12853562376199038858

`A178645(A008888(n))`
-/

namespace A008889.P12853562376199038858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178645 (A008888 n).toNat

end

end A008889.P12853562376199038858

namespace A008889

/-- `A178645(A008888(n))` -/
def P12853562376199038858.Spec : Prop :=
  ∀ n, P12853562376199038858.a n = A008889 n

end A008889

/-! ## A008889.P6312006895255821405

`A001065(A008888(n))`
-/

namespace A008889.P6312006895255821405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A008888 n).toNat

end

end A008889.P6312006895255821405

namespace A008889

/-- `A001065(A008888(n))` -/
def P6312006895255821405.Spec : Prop :=
  ∀ n, P6312006895255821405.a n = A008889 n

end A008889

/-! ## A008889.P740870281126209022

`filter[A008888(n), A380372(#)]`
-/

namespace A008889.P740870281126209022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008888 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380372 (f1 j).toNat = 1) n)

end

end A008889.P740870281126209022

namespace A008889

/-- `filter[A008888(n), A380372(#)]` -/
def P740870281126209022.Spec : Prop :=
  ∀ n, P740870281126209022.a n = A008889 n

end A008889

/-!
# A008890: Aliquot sequence starting at 168.

The programs for A008890, there is no canonical definition to state claims against.
-/

/-! ## A008890.P10739488859567820224

`A001065(a(n-1))` with `a(0)=168`
-/

namespace A008890.P10739488859567820224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [168] fun n a =>
  A001065 (a (n - 1)).toNat

end

end A008890.P10739488859567820224

/-!
# A008893: Number of equilateral triangles formed by triples of points taken from a hexagonal chunk of side n in the hexagonal lattice.

The programs for A008893, the canonical program `A008893.P3152059274839950108` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008893 has offset 0).

The definition of A008893 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008893.P2245098541128664006

`ogf((8x+26x^2+8x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A008893.P2245098541128664006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 26, 8] [1, -5, 10, -10, 5, -1] n

end

end A008893.P2245098541128664006

namespace A008893

/-- `ogf((8x+26x^2+8x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2245098541128664006.Spec : Prop :=
  ∀ n, P2245098541128664006.a n = A008893 n

/-- Found by the tactic `generating_function`. -/
theorem P2245098541128664006.correct : P2245098541128664006.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A008893, Nat.add_sub_cancel, A008893.P2245098541128664006.a, A008893.P3152059274839950108.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A008893

/-! ## A008893.P6449630172219528318

`n*(n+1)*(7*n*(n+1)+2)/4`
-/

namespace A008893.P6449630172219528318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) * (7 * n * (n + 1) + 2) : ℚ) / 4

end

end A008893.P6449630172219528318

namespace A008893

/-- `n*(n+1)*(7*n*(n+1)+2)/4` -/
def P6449630172219528318.Spec : Prop :=
  ∀ n, P6449630172219528318.a n = (A008893 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6449630172219528318.correct : P6449630172219528318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A008893, Nat.add_sub_cancel, A008893.P6449630172219528318.a, A008893.P3152059274839950108.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A008893, Nat.add_sub_cancel, A008893.P6449630172219528318.a, A008893.P3152059274839950108.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A008893

/-! ## A008893.P3152059274839950108

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=8, a(2)=66, a(3)=258, a(4)=710`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008893

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P3152059274839950108.Spec : Prop :=
  ∀ n, P3152059274839950108.a n = A008893 n

theorem P3152059274839950108.correct : P3152059274839950108.Spec := by
  intro n
  simp only [A008893]

end A008893

/-! ## A008893.P17915195799065676890

`2*A152041(n)`
-/

namespace A008893.P17915195799065676890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A152041 n

end

end A008893.P17915195799065676890

namespace A008893

/-- `2*A152041(n)` -/
def P17915195799065676890.Spec : Prop :=
  ∀ n, P17915195799065676890.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17915195799065676890.correct : P17915195799065676890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P17915195799065676890.a, A008893.P3152059274839950108.a] [A152041, A152041.P8938049667314349633.a]

end A008893

/-! ## A008893.P3066407820328021063

`∑[lcm(1+7*n², n)]`
-/

namespace A008893.P3066407820328021063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + 7 * n ^ 2) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008893.P3066407820328021063

namespace A008893

/-- `∑[lcm(1+7*n², n)]` -/
def P3066407820328021063.Spec : Prop :=
  ∀ n, (P3066407820328021063.a n : ℤ) = A008893 n

end A008893

/-! ## A008893.P2951413433922710479

`7*∑[n]²+C(n+1, 2)`
-/

namespace A008893.P2951413433922710479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + Nat.choose (n + 1) 2

end

end A008893.P2951413433922710479

namespace A008893

/-- `7*∑[n]²+C(n+1, 2)` -/
def P2951413433922710479.Spec : Prop :=
  ∀ n, (P2951413433922710479.a n : ℤ) = A008893 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2951413433922710479.correct : P2951413433922710479.Spec := by
  sequence_tactic Tactics.keepers_merged [A008893] [A008893.P2951413433922710479.f1, A008893.P2951413433922710479.a, A008893.P3152059274839950108.a] []

end A008893

/-! ## A008893.P727844373028949107

`(7*C(n+1, 2)+1)*∑[n]`
-/

namespace A008893.P727844373028949107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (7 * Nat.choose (n + 1) 2 + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A008893.P727844373028949107

namespace A008893

/-- `(7*C(n+1, 2)+1)*∑[n]` -/
def P727844373028949107.Spec : Prop :=
  ∀ n, (P727844373028949107.a n : ℤ) = A008893 n

/-- Found by the tactic `keepers_merged`. -/
theorem P727844373028949107.correct : P727844373028949107.Spec := by
  sequence_tactic Tactics.keepers_merged [A008893] [A008893.P727844373028949107.f1, A008893.P727844373028949107.a, A008893.P3152059274839950108.a] []

end A008893

/-! ## A008893.P17211016661965406750

`∑[a(n-1)+7]*∑[n]` with `a(0)=1, a(1)=7`
-/

namespace A008893.P17211016661965406750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 1) + 7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A008893.P17211016661965406750

namespace A008893

/-- `∑[a(n-1)+7]*∑[n]` -/
def P17211016661965406750.Spec : Prop :=
  ∀ n, (P17211016661965406750.a n : ℤ) = A008893 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17211016661965406750.correct : P17211016661965406750.Spec := by
  sequence_tactic Tactics.keepers_merged [A008893] [A008893.P17211016661965406750.f1, A008893.P17211016661965406750.f2, A008893.P17211016661965406750.a, A008893.P3152059274839950108.a] []

end A008893

/-! ## A008893.P16408144984807284395

`∑[A244727(n)+n]`
-/

namespace A008893.P16408144984807284395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244727 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008893.P16408144984807284395

namespace A008893

/-- `∑[A244727(n)+n]` -/
def P16408144984807284395.Spec : Prop :=
  ∀ n, P16408144984807284395.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16408144984807284395.correct : P16408144984807284395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P16408144984807284395.f1, A008893.P16408144984807284395.a, A008893.P3152059274839950108.a] [A244727, A244727.P13582992381757210735.a]

end A008893

/-! ## A008893.P16723588907183262187

`∑[n*A247541(n)]`
-/

namespace A008893.P16723588907183262187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A247541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A008893.P16723588907183262187

namespace A008893

/-- `∑[n*A247541(n)]` -/
def P16723588907183262187.Spec : Prop :=
  ∀ n, P16723588907183262187.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16723588907183262187.correct : P16723588907183262187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P16723588907183262187.f1, A008893.P16723588907183262187.a, A008893.P3152059274839950108.a] [A247541, A247541.P3935640903610456510.a]

end A008893

/-! ## A008893.P16567720459743255518

`A339483(n)-∑[n]²`
-/

namespace A008893.P16567720459743255518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339483 n - (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A008893.P16567720459743255518

namespace A008893

/-- `A339483(n)-∑[n]²` -/
def P16567720459743255518.Spec : Prop :=
  ∀ n, P16567720459743255518.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16567720459743255518.correct : P16567720459743255518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P16567720459743255518.f1, A008893.P16567720459743255518.a, A008893.P3152059274839950108.a] [A339483, A339483.P797388226000704005.a]

end A008893

/-! ## A008893.P826682177625623316

`∑[n]*A069099(n+1)`
-/

namespace A008893.P826682177625623316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A069099 (n + 1)

end

end A008893.P826682177625623316

namespace A008893

/-- `∑[n]*A069099(n+1)` -/
def P826682177625623316.Spec : Prop :=
  ∀ n, P826682177625623316.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P826682177625623316.correct : P826682177625623316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P826682177625623316.f1, A008893.P826682177625623316.a, A008893.P3152059274839950108.a] [A069099, A069099.P12335597801895064299.a]

end A008893

/-! ## A008893.P5269210576599356410

`∑[A118465(n)]-∑[n]²`
-/

namespace A008893.P5269210576599356410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118465 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ)

end

end A008893.P5269210576599356410

namespace A008893

/-- `∑[A118465(n)]-∑[n]²` -/
def P5269210576599356410.Spec : Prop :=
  ∀ n, P5269210576599356410.a n = A008893 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5269210576599356410.correct : P5269210576599356410.Spec := by
  sequence_tactic Tactics.window7_closers_references [A008893] [A008893.P5269210576599356410.f1, A008893.P5269210576599356410.f2, A008893.P5269210576599356410.a, A008893.P3152059274839950108.a] [A118465, A118465.P10404194839924419518.a]

end A008893

/-! ## A008893.P10683483566556243299

`lcm((2*n+1)²-C(n, 2)-n, A000217(n))`
-/

namespace A008893.P10683483566556243299
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (((2 * n + 1) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ) - (n : ℤ)) (A000217 n)

end

end A008893.P10683483566556243299

namespace A008893

/-- `lcm((2*n+1)²-C(n, 2)-n, A000217(n))` -/
def P10683483566556243299.Spec : Prop :=
  ∀ n, (P10683483566556243299.a n : ℤ) = A008893 n

end A008893

/-! ## A008893.P7415279852822591268

`A172077(n)+A051895(n)`
-/

namespace A008893.P7415279852822591268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172077 n + A051895 n

end

end A008893.P7415279852822591268

namespace A008893

/-- `A172077(n)+A051895(n)` -/
def P7415279852822591268.Spec : Prop :=
  ∀ n, P7415279852822591268.a n = A008893 n

end A008893

/-! ## A008893.P16232326324606050489

`A160747(n)-A003215(n)`
-/

namespace A008893.P16232326324606050489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160747 n - A003215 n

end

end A008893.P16232326324606050489

namespace A008893

/-- `A160747(n)-A003215(n)` -/
def P16232326324606050489.Spec : Prop :=
  ∀ n, P16232326324606050489.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16232326324606050489.correct : P16232326324606050489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P16232326324606050489.a, A008893.P3152059274839950108.a] [A003215, A003215.P5851317289441473820.a, A160747, A160747.P16618003973295066476.a]

end A008893

/-! ## A008893.P84032780517489654

`A007204(n)-A160767(n)`
-/

namespace A008893.P84032780517489654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007204 n - A160767 n

end

end A008893.P84032780517489654

namespace A008893

/-- `A007204(n)-A160767(n)` -/
def P84032780517489654.Spec : Prop :=
  ∀ n, P84032780517489654.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P84032780517489654.correct : P84032780517489654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P84032780517489654.a, A008893.P3152059274839950108.a] [A007204, A007204.P4435489401006619676.a, A160767, A160767.P14500375587831296469.a]

end A008893

/-! ## A008893.P124274519263743481

`A297662(n+1)+A219086(n)`
-/

namespace A008893.P124274519263743481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297662 (n + 1) + A219086 n

end

end A008893.P124274519263743481

namespace A008893

/-- `A297662(n+1)+A219086(n)` -/
def P124274519263743481.Spec : Prop :=
  ∀ n, P124274519263743481.a n = A008893 n

end A008893

/-! ## A008893.P4880218394621840201

`A070302(n+1)-A072025(n)`
-/

namespace A008893.P4880218394621840201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070302 (n + 1) - A072025 n

end

end A008893.P4880218394621840201

namespace A008893

/-- `A070302(n+1)-A072025(n)` -/
def P4880218394621840201.Spec : Prop :=
  ∀ n, P4880218394621840201.a n = A008893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4880218394621840201.correct : P4880218394621840201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A008893] [A008893.P4880218394621840201.a, A008893.P3152059274839950108.a] [A070302, A070302.P9135601778646427525.a, A072025, A072025.P5013716484922619372.a]

end A008893

/-! ## A008893.P11339812702865238171

`A000217(n)+7*A000537(n)`
-/

namespace A008893.P11339812702865238171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + 7 * A000537 n

end

end A008893.P11339812702865238171

namespace A008893

/-- `A000217(n)+7*A000537(n)` -/
def P11339812702865238171.Spec : Prop :=
  ∀ n, P11339812702865238171.a n = A008893 n

end A008893

/-!
# A008894: 3x - 1 sequence starting at 36.

The programs for A008894, the canonical program `A008894.P11531184481193244135` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008894 has offset 0).

The definition of A008894 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A008894.P11531184481193244135

`ogf((36+18x+9x^2+26x^3+13x^4+2x^5+x^6+47x^7+2x^8+x^9-31x^10+x^11-46x^12-23x^13)/(1-x^5))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A008894

/-- `ogf((36+18x+9x^2+26x^3+13x^4+2x^5+x^6+47x^7+2x^8+x^9-31x^10+x^11-46x^12-23x^13)/(1-x^5))` -/
def P11531184481193244135.Spec : Prop :=
  ∀ n, P11531184481193244135.a n = A008894 n

theorem P11531184481193244135.correct : P11531184481193244135.Spec := by
  intro n
  simp only [A008894]

end A008894

/-!
# A008895: The 3x-1 map: a(n) = n/2 if n is even, 3n-1 if n is odd.

The programs for A008895, the canonical program `A008895.P2495746317080168951` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008895 has offset 0).

The definition of A008895 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008895.P2495746317080168951

`A001281(a(n-1))` with `a(0)=63`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008895

/-- `A001281(a(n-1))` -/
def P2495746317080168951.Spec : Prop :=
  ∀ n, P2495746317080168951.a n = A008895 n

theorem P2495746317080168951.correct : P2495746317080168951.Spec := by
  intro n
  simp only [A008895]

end A008895

/-!
# A008896: 3x - 1 sequence starting at 66.

The programs for A008896, the canonical program `A008896.P9510152395807805343` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008896 has offset 0).

The definition of A008896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008896.P9510152395807805343

`A001281(a(n-1))` with `a(0)=66`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008896

/-- `A001281(a(n-1))` -/
def P9510152395807805343.Spec : Prop :=
  ∀ n, P9510152395807805343.a n = A008896 n

theorem P9510152395807805343.correct : P9510152395807805343.Spec := by
  intro n
  simp only [A008896]

end A008896

/-!
# A008897: x->x/2 if x even, x->3x-1 if x odd.

The programs for A008897, the canonical program `A008897.P17580086680733222442` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008897 has offset 0).

The definition of A008897 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008897.P17580086680733222442

`A001281(a(A023443(n)))` with `a(0)=83`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008897

/-- `A001281(a(A023443(n)))` -/
def P17580086680733222442.Spec : Prop :=
  ∀ n, P17580086680733222442.a n = A008897 n

theorem P17580086680733222442.correct : P17580086680733222442.Spec := by
  intro n
  simp only [A008897]

end A008897

/-!
# A008898: Trajectory of 84 under the map x -> x/2 for x even, x -> 3x - 1 for x odd.

The programs for A008898, the canonical program `A008898.P5153367433346883263` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008898 has offset 0).

The definition of A008898 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008898.P5153367433346883263

`A001281(a(n-1))` with `a(0)=84`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008898

/-- `A001281(a(n-1))` -/
def P5153367433346883263.Spec : Prop :=
  ∀ n, P5153367433346883263.a n = A008898 n

theorem P5153367433346883263.correct : P5153367433346883263.Spec := by
  intro n
  simp only [A008898]

end A008898

/-!
# A008899: x -> x/2 if x even, x -> 3x - 1 if x odd.

The programs for A008899, the canonical program `A008899.P8923274985076799054` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A008899 has offset 0).

The definition of A008899 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A008899.P8923274985076799054

`A001281(a(n-1))` with `a(0)=87`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A008899

/-- `A001281(a(n-1))` -/
def P8923274985076799054.Spec : Prop :=
  ∀ n, P8923274985076799054.a n = A008899 n

theorem P8923274985076799054.correct : P8923274985076799054.Spec := by
  intro n
  simp only [A008899]

end A008899

