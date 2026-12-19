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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C050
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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
import Seq.Opaque.C011
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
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
# A029600: Numbers in the (2,3)-Pascal triangle (by row).

The programs for A029600, the canonical program `A029600.P2492956066166208649` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029600 has offset 0).

The definition of A029600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029600.P2492956066166208649

`T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029600

/-- `T(n-1,k-1)+T(n-1,k)` -/
def P2492956066166208649.Spec : Prop :=
  ∀ n, (P2492956066166208649.a n : ℤ) = A029600 n

theorem P2492956066166208649.correct : P2492956066166208649.Spec := by
  intro n
  simp only [A029600]

end A029600

/-! ## A029600.P4341123093321453415

`T(n-1,k)-floor(-T(n-1,k-1))` with `a(0)=1, a(1)=2, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A029600.P4341123093321453415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n)

end

end A029600.P4341123093321453415

namespace A029600

/-- `T(n-1,k)-floor(-T(n-1,k-1))` -/
def P4341123093321453415.Spec : Prop :=
  ∀ n, P4341123093321453415.a n = A029600 n

end A029600

/-! ## A029600.P17469502649001148266

`2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A029600.P17469502649001148266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A029600.P17469502649001148266

namespace A029600

/-- `2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P17469502649001148266.Spec : Prop :=
  ∀ n, P17469502649001148266.a n = A029600 n

end A029600

/-! ## A029600.P10207586607632482504

`T(row(n)-1, col(n))+T(n-1,k-1)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A029600.P10207586607632482504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n

end

end A029600.P10207586607632482504

namespace A029600

/-- `T(row(n)-1, col(n))+T(n-1,k-1)` -/
def P10207586607632482504.Spec : Prop :=
  ∀ n, (P10207586607632482504.a n : ℤ) = A029600 n

end A029600

/-! ## A029600.P15314814215953961738

`A029618(n)+A008482(n)`
-/

namespace A029600.P15314814215953961738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 n + A008482 n

end

end A029600.P15314814215953961738

namespace A029600

/-- `A029618(n)+A008482(n)` -/
def P15314814215953961738.Spec : Prop :=
  ∀ n, P15314814215953961738.a n = A029600 n

end A029600

/-! ## A029600.P11179792069516844877

`A029618(n)-A037012(n)`
-/

namespace A029600.P11179792069516844877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 n - A037012 n

end

end A029600.P11179792069516844877

namespace A029600

/-- `A029618(n)-A037012(n)` -/
def P11179792069516844877.Spec : Prop :=
  ∀ n, P11179792069516844877.a n = A029600 n

end A029600

/-! ## A029600.P6364138794063411097

`A134059(n)-A097805(n+1)`
-/

namespace A029600.P6364138794063411097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134059 n - A097805 (n + 1)

end

end A029600.P6364138794063411097

namespace A029600

/-- `A134059(n)-A097805(n+1)` -/
def P6364138794063411097.Spec : Prop :=
  ∀ n, P6364138794063411097.a n = A029600 n

end A029600

/-! ## A029600.P4413134859156481687

`A093561(n)+2*A008482(n)`
-/

namespace A029600.P4413134859156481687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093561 n + 2 * A008482 n

end

end A029600.P4413134859156481687

namespace A029600

/-- `A093561(n)+2*A008482(n)` -/
def P4413134859156481687.Spec : Prop :=
  ∀ n, P4413134859156481687.a n = A029600 n

end A029600

/-! ## A029600.P10691670351604186368

`2*A029618(n)-A093561(n)`
-/

namespace A029600.P10691670351604186368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029618 n - A093561 n

end

end A029600.P10691670351604186368

namespace A029600

/-- `2*A029618(n)-A093561(n)` -/
def P10691670351604186368.Spec : Prop :=
  ∀ n, P10691670351604186368.a n = A029600 n

end A029600

/-! ## A029600.P8863762344927343442

`A093561(n)-2*A037012(n)`
-/

namespace A029600.P8863762344927343442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093561 n - 2 * A037012 n

end

end A029600.P8863762344927343442

namespace A029600

/-- `A093561(n)-2*A037012(n)` -/
def P8863762344927343442.Spec : Prop :=
  ∀ n, P8863762344927343442.a n = A029600 n

end A029600

/-! ## A029600.P14692567842436131174

`A134058(n)+A097805(A000007(n)+n)`
-/

namespace A029600.P14692567842436131174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134058 n + A097805 (A000007 n + (n : ℤ)).toNat

end

end A029600.P14692567842436131174

namespace A029600

/-- `A134058(n)+A097805(A000007(n)+n)` -/
def P14692567842436131174.Spec : Prop :=
  ∀ n, P14692567842436131174.a n = A029600 n

end A029600

/-! ## A029600.P6961299554680418106

`A007318(n)+A132200(n)-A029618(n)`
-/

namespace A029600.P6961299554680418106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A132200 n - A029618 n)

end

end A029600.P6961299554680418106

namespace A029600

/-- `A007318(n)+A132200(n)-A029618(n)` -/
def P6961299554680418106.Spec : Prop :=
  ∀ n, P6961299554680418106.a n = A029600 n

end A029600

/-! ## A029600.P542556167616954382

`A029618(n)+A097805(n)-A071919(n)`
-/

namespace A029600.P542556167616954382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 n + (A097805 n - A071919 n)

end

end A029600.P542556167616954382

namespace A029600

/-- `A029618(n)+A097805(n)-A071919(n)` -/
def P542556167616954382.Spec : Prop :=
  ∀ n, P542556167616954382.a n = A029600 n

end A029600

/-! ## A029600.P3524181753340198926

`A097805(n)+A132200(n)-A134058(n)`
-/

namespace A029600.P3524181753340198926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n + (A132200 n - A134058 n)

end

end A029600.P3524181753340198926

namespace A029600

/-- `A097805(n)+A132200(n)-A134058(n)` -/
def P3524181753340198926.Spec : Prop :=
  ∀ n, P3524181753340198926.a n = A029600 n

end A029600

/-! ## A029600.P7059617313787955557

`A134058(n)-(A000007(n)-A097805(n))`
-/

namespace A029600.P7059617313787955557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134058 n - (A000007 n - A097805 n)

end

end A029600.P7059617313787955557

namespace A029600

/-- `A134058(n)-(A000007(n)-A097805(n))` -/
def P7059617313787955557.Spec : Prop :=
  ∀ n, P7059617313787955557.a n = A029600 n

end A029600

/-! ## A029600.P3393845154448944140

`A029618(n+1)+A134059(n)-A134059(n+1)`
-/

namespace A029600.P3393845154448944140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (n + 1) + (A134059 n - A134059 (n + 1))

end

end A029600.P3393845154448944140

namespace A029600

/-- `A029618(n+1)+A134059(n)-A134059(n+1)` -/
def P3393845154448944140.Spec : Prop :=
  ∀ n, P3393845154448944140.a n = A029600 n

end A029600

/-! ## A029600.P773523710823477004

`A029618(n-(2*col(n)-row(n)))`
-/

namespace A029600.P773523710823477004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 ((n : ℤ) - ((2 * SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))).toNat

end

end A029600.P773523710823477004

namespace A029600

/-- `A029618(n-(2*col(n)-row(n)))` -/
def P773523710823477004.Spec : Prop :=
  ∀ n, P773523710823477004.a n = A029600 n

end A029600

/-! ## A029600.P5091657699386551978

`A135089(n)-A163300(A029618(n))/2`
-/

namespace A029600.P5091657699386551978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135089 n : ℚ) - (A163300 (A029618 n).toNat : ℚ) / 2

end

end A029600.P5091657699386551978

namespace A029600

/-- `A135089(n)-A163300(A029618(n))/2` -/
def P5091657699386551978.Spec : Prop :=
  ∀ n, P5091657699386551978.a n = (A029600 n : ℚ)

end A029600

/-!
# A029601: Distinct numbers in the (2,3)-Pascal triangle A029600.

The programs for A029601, there is no canonical definition to state claims against.
-/

/-! ## A029601.P13440631194072824818

`A029600(lt[A093125(3*n+1), A029600(n)])`
-/

namespace A029601.P13440631194072824818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093125 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029601.P13440631194072824818

/-!
# A029602: Numbers in the (2,3)-Pascal triangle A029600 that are different from 2.

The programs for A029602, the canonical program `A029602.P17484522019513619323` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029602 has offset 0).

The definition of A029602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029602.P17484522019513619323

`A029600(comp[∑[n+1]])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029602

/-- `A029600(comp[∑[n+1]])` -/
def P17484522019513619323.Spec : Prop :=
  ∀ n, P17484522019513619323.a n = A029602 n

theorem P17484522019513619323.correct : P17484522019513619323.Spec := by
  intro n
  simp only [A029602]

end A029602

/-!
# A029603: Numbers in the (2,3)-Pascal triangle A029600 that are different from 3.

The programs for A029603, the canonical program `A029603.P17165565516656313963` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029603 has offset 0).

The definition of A029603 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029603.P17165565516656313963

`A029600(comp[∑[n+2]])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029603

/-- `A029600(comp[∑[n+2]])` -/
def P17165565516656313963.Spec : Prop :=
  ∀ n, P17165565516656313963.a n = A029603 n

theorem P17165565516656313963.correct : P17165565516656313963.Spec := by
  intro n
  simp only [A029603]

end A029603

/-!
# A029604: Odd numbers in the (2,3)-Pascal triangle A029600.

The programs for A029604, the canonical program `A029604.P13707946123768568608` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029604 has offset 0).

The definition of A029604 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8312 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029604.P13707946123768568608

`filter[T(n-1,k)+T(n-1,k-1), #%2]` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029604

/-- `filter[T(n-1,k)+T(n-1,k-1), #%2]` -/
def P13707946123768568608.Spec : Prop :=
  ∀ n, (P13707946123768568608.a n : ℤ) = A029604 n

theorem P13707946123768568608.correct : P13707946123768568608.Spec := by
  intro n
  simp only [A029604]

end A029604

/-! ## A029604.P8752171454286383504

`filter[A029600(n), #%2]`
-/

namespace A029604.P8752171454286383504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A029604.P8752171454286383504

namespace A029604

/-- `filter[A029600(n), #%2]` -/
def P8752171454286383504.Spec : Prop :=
  ∀ n, P8752171454286383504.a n = A029604 n

end A029604

/-! ## A029604.P6160767166410733694

`A029600(eq[1, A029600(n)%2])`
-/

namespace A029604.P6160767166410733694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029600 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029604.P6160767166410733694

namespace A029604

/-- `A029600(eq[1, A029600(n)%2])` -/
def P6160767166410733694.Spec : Prop :=
  ∀ n, P6160767166410733694.a n = A029604 n

end A029604

/-! ## A029604.P10003929257670049133

`filter[A029600(n), A000035(#)]`
-/

namespace A029604.P10003929257670049133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029604.P10003929257670049133

namespace A029604

/-- `filter[A029600(n), A000035(#)]` -/
def P10003929257670049133.Spec : Prop :=
  ∀ n, P10003929257670049133.a n = A029604 n

end A029604

/-! ## A029604.P15924057417026395739

`filter[A029602(n), A000035(#)]`
-/

namespace A029604.P15924057417026395739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029602 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029604.P15924057417026395739

namespace A029604

/-- `filter[A029602(n), A000035(#)]` -/
def P15924057417026395739.Spec : Prop :=
  ∀ n, P15924057417026395739.a n = A029604 n

end A029604

/-! ## A029604.P3547443675815856397

`filter[A029602(n), A267256(#)]`
-/

namespace A029604.P3547443675815856397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029602 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A029604.P3547443675815856397

namespace A029604

/-- `filter[A029602(n), A267256(#)]` -/
def P3547443675815856397.Spec : Prop :=
  ∀ n, P3547443675815856397.a n = A029604 n

end A029604

/-!
# A029605: Even numbers in the (2,3)-Pascal triangle A029600.

The programs for A029605, the canonical program `A029605.P16380856234104959793` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029605 has offset 0).

The definition of A029605 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9066 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029605.P14994684779407429263

`2*A051433(n)`
-/

namespace A029605.P14994684779407429263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051433 n

end

end A029605.P14994684779407429263

namespace A029605

/-- `2*A051433(n)` -/
def P14994684779407429263.Spec : Prop :=
  ∀ n, P14994684779407429263.a n = A029605 n

end A029605

/-! ## A029605.P7880344193065505180

`A051433(n-char[1])+A051433(n)`
-/

namespace A029605.P7880344193065505180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051433 (n - (if ∃ j, f1 j = n then 1 else 0)) + A051433 n

end

end A029605.P7880344193065505180

namespace A029605

/-- `A051433(n-char[1])+A051433(n)` -/
def P7880344193065505180.Spec : Prop :=
  ∀ n, P7880344193065505180.a n = A029605 n

end A029605

/-! ## A029605.P12323597240364302199

`A051433(n)+A051433(n)^(A000040(n+1)%2)`
-/

namespace A029605.P12323597240364302199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051433 n : ℚ) + (A051433 n : ℚ) ^ (Int.tmod (A000040 (n + 1)) 2 : ℤ)

end

end A029605.P12323597240364302199

namespace A029605

/-- `A051433(n)+A051433(n)^(A000040(n+1)%2)` -/
def P12323597240364302199.Spec : Prop :=
  ∀ n, P12323597240364302199.a n = (A029605 n : ℚ)

end A029605

/-! ## A029605.P8032162018570417553

`A051433(n)+A051433(n)^gcd(5, A031370(n+1))`
-/

namespace A029605.P8032162018570417553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051433 n + A051433 n ^ Int.gcd 5 (A031370 (n + 1))

end

end A029605.P8032162018570417553

namespace A029605

/-- `A051433(n)+A051433(n)^gcd(5, A031370(n+1))` -/
def P8032162018570417553.Spec : Prop :=
  ∀ n, P8032162018570417553.a n = A029605 n

end A029605

/-! ## A029605.P16380856234104959793

`A029600(eq[0, A029600(n)%2])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029605

/-- `A029600(eq[0, A029600(n)%2])` -/
def P16380856234104959793.Spec : Prop :=
  ∀ n, P16380856234104959793.a n = A029605 n

theorem P16380856234104959793.correct : P16380856234104959793.Spec := by
  intro n
  simp only [A029605]

end A029605

/-! ## A029605.P56260973111988910

`A029603(lt[and(1, A029603(n)), 1])`
-/

namespace A029605.P56260973111988910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A029603 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029603 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A029605.P56260973111988910

namespace A029605

/-- `A029603(lt[and(1, A029603(n)), 1])` -/
def P56260973111988910.Spec : Prop :=
  ∀ n, P56260973111988910.a n = A029605 n

end A029605

/-! ## A029605.P10905716897112311357

`A004277(A051433(n))`
-/

namespace A029605.P10905716897112311357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A051433 n).toNat

end

end A029605.P10905716897112311357

namespace A029605

/-- `A004277(A051433(n))` -/
def P10905716897112311357.Spec : Prop :=
  ∀ n, P10905716897112311357.a n = A029605 n

end A029605

/-! ## A029605.P15164677247336442911

`filter[A029600(n), A059841(#)]`
-/

namespace A029605.P15164677247336442911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029605.P15164677247336442911

namespace A029605

/-- `filter[A029600(n), A059841(#)]` -/
def P15164677247336442911.Spec : Prop :=
  ∀ n, P15164677247336442911.a n = A029605 n

end A029605

/-! ## A029605.P3014489314955721595

`filter[A029603(n), A059841(#)]`
-/

namespace A029605.P3014489314955721595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029603 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029605.P3014489314955721595

namespace A029605

/-- `filter[A029603(n), A059841(#)]` -/
def P3014489314955721595.Spec : Prop :=
  ∀ n, P3014489314955721595.a n = A029605 n

end A029605

/-! ## A029605.P505846611124020792

`filter[A029600(n+1), A135528(#)]`
-/

namespace A029605.P505846611124020792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A029605.P505846611124020792

namespace A029605

/-- `filter[A029600(n+1), A135528(#)]` -/
def P505846611124020792.Spec : Prop :=
  ∀ n, P505846611124020792.a n = A029605 n

end A029605

/-!
# A029606: Odd numbers in the (2,3)-Pascal triangle A029600 that are different from 3.

The programs for A029606, the canonical program `A029606.P5577856159838311667` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029606 has offset 0).

The definition of A029606 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029606.P5577856159838311667

`A029604(lt[n%2, A029652(n+1)])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029606

/-- `A029604(lt[n%2, A029652(n+1)])` -/
def P5577856159838311667.Spec : Prop :=
  ∀ n, P5577856159838311667.a n = A029606 n

theorem P5577856159838311667.correct : P5577856159838311667.Spec := by
  intro n
  simp only [A029606]

end A029606

/-! ## A029606.P6227990069921433566

`A029604(lt[n, A029652(n+1)²])`
-/

namespace A029606.P6227990069921433566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029652 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029604 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029606.P6227990069921433566

namespace A029606

/-- `A029604(lt[n, A029652(n+1)²])` -/
def P6227990069921433566.Spec : Prop :=
  ∀ n, P6227990069921433566.a n = A029606 n

end A029606

/-! ## A029606.P6703548342135833421

`A029603(lt[0, and(1, A029603(n))])`
-/

namespace A029606.P6703548342135833421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A029603 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029603 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029606.P6703548342135833421

namespace A029606

/-- `A029603(lt[0, and(1, A029603(n))])` -/
def P6703548342135833421.Spec : Prop :=
  ∀ n, P6703548342135833421.a n = A029606 n

end A029606

/-! ## A029606.P8034767890951969489

`filter[A029603(n), A000035(#)]`
-/

namespace A029606.P8034767890951969489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029603 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029606.P8034767890951969489

namespace A029606

/-- `filter[A029603(n), A000035(#)]` -/
def P8034767890951969489.Spec : Prop :=
  ∀ n, P8034767890951969489.a n = A029606 n

end A029606

/-! ## A029606.P4195953074643240098

`filter[A029604(n), A267683(#)]`
-/

namespace A029606.P4195953074643240098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (f1 j).toNat = 1) n)

end

end A029606.P4195953074643240098

namespace A029606

/-- `filter[A029604(n), A267683(#)]` -/
def P4195953074643240098.Spec : Prop :=
  ∀ n, P4195953074643240098.a n = A029606 n

end A029606

/-!
# A029607: Even numbers in the (2,3)-Pascal triangle A029600 that are different from 2.

The programs for A029607, the canonical program `A029607.P1574991405031157313` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029607 has offset 1).

The definition of A029607 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9843 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029607.P5112796916891210396

`2*A051434(n)`
-/

namespace A029607.P5112796916891210396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051434 n

end

end A029607.P5112796916891210396

namespace A029607

/-- `2*A051434(n)` -/
def P5112796916891210396.Spec : Prop :=
  ∀ n, P5112796916891210396.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P13430951324458840228

`2*(A051429(n)+sqrt(A014727(n)))`
-/

namespace A029607.P13430951324458840228
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((A051429 n : ℝ) + Real.sqrt (A014727 n : ℝ))

end

end A029607.P13430951324458840228

namespace A029607

/-- `2*(A051429(n)+sqrt(A014727(n)))` -/
def P13430951324458840228.Spec : Prop :=
  ∀ n, P13430951324458840228.a n = (A029607 (n + 1) : ℝ)

end A029607

/-! ## A029607.P15121566240419124637

`2*(A051429(n)+A014428(n+1))`
-/

namespace A029607.P15121566240419124637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051429 n + A014428 (n + 1))

end

end A029607.P15121566240419124637

namespace A029607

/-- `2*(A051429(n)+A014428(n+1))` -/
def P15121566240419124637.Spec : Prop :=
  ∀ n, P15121566240419124637.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P17376003019616830019

`A051434(lcm(n, A033999(n)))+A051434(n)`
-/

namespace A029607.P17376003019616830019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051434 (Int.lcm (n : ℤ) (A033999 n)) + A051434 n

end

end A029607.P17376003019616830019

namespace A029607

/-- `A051434(lcm(n, A033999(n)))+A051434(n)` -/
def P17376003019616830019.Spec : Prop :=
  ∀ n, P17376003019616830019.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P1574991405031157313

`A029605(lt[2, A029605(n)])`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029607

/-- `A029605(lt[2, A029605(n)])` -/
def P1574991405031157313.Spec : Prop :=
  ∀ n, P1574991405031157313.a n = A029607 (n + 1)

theorem P1574991405031157313.correct : P1574991405031157313.Spec := by
  intro n
  simp only [A029607, Nat.add_sub_cancel]

end A029607

/-! ## A029607.P3078278885322191880

`2*A051433(lt[1, A051433(n)])`
-/

namespace A029607.P3078278885322191880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051433 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051433 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029607.P3078278885322191880

namespace A029607

/-- `2*A051433(lt[1, A051433(n)])` -/
def P3078278885322191880.Spec : Prop :=
  ∀ n, P3078278885322191880.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P14109089456671405813

`2*(A051429(n)+A007318(A268232(n+1)))`
-/

namespace A029607.P14109089456671405813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051429 n + A007318 (A268232 (n + 1)).toNat)

end

end A029607.P14109089456671405813

namespace A029607

/-- `2*(A051429(n)+A007318(A268232(n+1)))` -/
def P14109089456671405813.Spec : Prop :=
  ∀ n, P14109089456671405813.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P11334098467993722158

`A249757(A268232(n+1))`
-/

namespace A029607.P11334098467993722158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249757 (A268232 (n + 1)).toNat

end

end A029607.P11334098467993722158

namespace A029607

/-- `A249757(A268232(n+1))` -/
def P11334098467993722158.Spec : Prop :=
  ∀ n, P11334098467993722158.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P1946137035069903380

`filter[A029605(n), A005171(#)]`
-/

namespace A029607.P1946137035069903380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A029607.P1946137035069903380

namespace A029607

/-- `filter[A029605(n), A005171(#)]` -/
def P1946137035069903380.Spec : Prop :=
  ∀ n, P1946137035069903380.a n = A029607 (n + 1)

end A029607

/-! ## A029607.P17304178988831791628

`filter[A029605(n), A066247(#)]`
-/

namespace A029607.P17304178988831791628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A029607.P17304178988831791628

namespace A029607

/-- `filter[A029605(n), A066247(#)]` -/
def P17304178988831791628.Spec : Prop :=
  ∀ n, P17304178988831791628.a n = A029607 (n + 1)

end A029607

/-!
# A029608: Distinct odd numbers in (2,3)-Pascal triangle A029600.

The programs for A029608, there is no canonical definition to state claims against.
-/

/-! ## A029608.P15262750607490351028

`A029601(eq[1, gcd(2, A029601(n))])`
-/

namespace A029608.P15262750607490351028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A029601 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029601 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029608.P15262750607490351028

/-! ## A029608.P12383523048560652138

`filter[A029601(n), A000035(#)]`
-/

namespace A029608.P12383523048560652138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029608.P12383523048560652138

/-! ## A029608.P6916256902313401636

`A000005(eq[n, A165417(n)]²)`
-/

namespace A029608.P6916256902313401636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165417 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2)

end

end A029608.P6916256902313401636

/-!
# A029609: Central numbers in the (2,3)-Pascal triangle A029600.

The programs for A029609, the canonical program `A029609.P12791470884905269588` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029609 has offset 0).

The definition of A029609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029609.P2343641343951566819

`(4-2/n)*a(n-1)` with `a(0)=1, a(1)=5`
-/

namespace A029609.P2343641343951566819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n a =>
  (4 - 2 / (n : ℚ)) * a (n - 1)

end

end A029609.P2343641343951566819

namespace A029609

/-- `(4-2/n)*a(n-1)` -/
def P2343641343951566819.Spec : Prop :=
  ∀ n, P2343641343951566819.a n = (A029609 n : ℚ)

end A029609

/-! ## A029609.P5743537954476908570

`2*(2-n^(-1))*a(n-1)` with `a(0)=1, a(1)=5`
-/

namespace A029609.P5743537954476908570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * a (n - 1))

end

end A029609.P5743537954476908570

namespace A029609

/-- `2*(2-n^(-1))*a(n-1)` -/
def P5743537954476908570.Spec : Prop :=
  ∀ n, P5743537954476908570.a n = (A029609 n : ℚ)

end A029609

/-! ## A029609.P16444617249680961849

`record[a(n-1)/(floor(n/2)/n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A029609.P16444617249680961849
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029609.P16444617249680961849

namespace A029609

/-- `record[a(n-1)/(floor(n/2)/n-1)]` -/
def P16444617249680961849.Spec : Prop :=
  ∀ n, P16444617249680961849.a n = (A029609 n : ℚ)

end A029609

/-! ## A029609.P12791470884905269588

`A100320(n)+record[A138364(n)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029609

/-- `A100320(n)+record[A138364(n)]` -/
def P12791470884905269588.Spec : Prop :=
  ∀ n, P12791470884905269588.a n = A029609 n

theorem P12791470884905269588.correct : P12791470884905269588.Spec := by
  intro n
  simp only [A029609]

end A029609

/-! ## A029609.P6111675674463241847

`record[A008706(n)*A097331(n)]`
-/

namespace A029609.P6111675674463241847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n * A097331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029609.P6111675674463241847

namespace A029609

/-- `record[A008706(n)*A097331(n)]` -/
def P6111675674463241847.Spec : Prop :=
  ∀ n, P6111675674463241847.a n = A029609 n

end A029609

/-! ## A029609.P7061926522881023827

`2*A029651(n)-A088218(n)`
-/

namespace A029609.P7061926522881023827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029651 n - A088218 n

end

end A029609.P7061926522881023827

namespace A029609

/-- `2*A029651(n)-A088218(n)` -/
def P7061926522881023827.Spec : Prop :=
  ∀ n, P7061926522881023827.a n = A029609 n

end A029609

/-! ## A029609.P11236497090159447807

`2*A100320(n)-A029651(n)`
-/

namespace A029609.P11236497090159447807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100320 n - A029651 n

end

end A029609.P11236497090159447807

namespace A029609

/-- `2*A100320(n)-A029651(n)` -/
def P11236497090159447807.Spec : Prop :=
  ∀ n, P11236497090159447807.a n = A029609 n

end A029609

/-! ## A029609.P14698588383931413471

`(A146534(n)+A000984(n))/2`
-/

namespace A029609.P14698588383931413471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146534 n + A000984 n : ℚ) / 2

end

end A029609.P14698588383931413471

namespace A029609

/-- `(A146534(n)+A000984(n))/2` -/
def P14698588383931413471.Spec : Prop :=
  ∀ n, P14698588383931413471.a n = (A029609 n : ℚ)

end A029609

/-! ## A029609.P14102343820428531230

`(A144706(n)+A100320(n))/2`
-/

namespace A029609.P14102343820428531230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144706 n + A100320 n : ℚ) / 2

end

end A029609.P14102343820428531230

namespace A029609

/-- `(A144706(n)+A100320(n))/2` -/
def P14102343820428531230.Spec : Prop :=
  ∀ n, P14102343820428531230.a n = (A029609 n : ℚ)

end A029609

/-! ## A029609.P9849291024027734167

`gcd(5, A154638(n))*A088218(n)`
-/

namespace A029609.P9849291024027734167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 5 (A154638 n) : ℤ) * A088218 n

end

end A029609.P9849291024027734167

namespace A029609

/-- `gcd(5, A154638(n))*A088218(n)` -/
def P9849291024027734167.Spec : Prop :=
  ∀ n, P9849291024027734167.a n = A029609 n

end A029609

/-! ## A029609.P6612422773974295244

`A100320(n)+A037952(A004273(n))`
-/

namespace A029609.P6612422773974295244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100320 n + A037952 (A004273 n).toNat

end

end A029609.P6612422773974295244

namespace A029609

/-- `A100320(n)+A037952(A004273(n))` -/
def P6612422773974295244.Spec : Prop :=
  ∀ n, P6612422773974295244.a n = A029609 n

end A029609

/-! ## A029609.P6086198271614021859

`A028329(n)-A126930(A004273(n))`
-/

namespace A029609.P6086198271614021859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028329 n - A126930 (A004273 n).toNat

end

end A029609.P6086198271614021859

namespace A029609

/-- `A028329(n)-A126930(A004273(n))` -/
def P6086198271614021859.Spec : Prop :=
  ∀ n, P6086198271614021859.a n = A029609 n

end A029609

/-! ## A029609.P17751272043885920166

`A008706(A004273(n))*A120588(n)`
-/

namespace A029609.P17751272043885920166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (A004273 n).toNat * A120588 n

end

end A029609.P17751272043885920166

namespace A029609

/-- `A008706(A004273(n))*A120588(n)` -/
def P17751272043885920166.Spec : Prop :=
  ∀ n, P17751272043885920166.a n = A029609 n

end A029609

/-! ## A029609.P1021354348618631174

`A100320(n)+A126869(A004277(n))/2`
-/

namespace A029609.P1021354348618631174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100320 n : ℚ) + (A126869 (A004277 n).toNat : ℚ) / 2

end

end A029609.P1021354348618631174

namespace A029609

/-- `A100320(n)+A126869(A004277(n))/2` -/
def P1021354348618631174.Spec : Prop :=
  ∀ n, P1021354348618631174.a n = (A029609 n : ℚ)

end A029609

/-! ## A029609.P2221397278801275208

`A029651(n)+A100320(n)-A000984(n)`
-/

namespace A029609.P2221397278801275208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029651 n + (A100320 n - A000984 n)

end

end A029609.P2221397278801275208

namespace A029609

/-- `A029651(n)+A100320(n)-A000984(n)` -/
def P2221397278801275208.Spec : Prop :=
  ∀ n, P2221397278801275208.a n = A029609 n

end A029609

/-! ## A029609.P11620538429521070859

`A000984(n)+A144706(n)-A029651(n)`
-/

namespace A029609.P11620538429521070859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A144706 n - A029651 n)

end

end A029609.P11620538429521070859

namespace A029609

/-- `A000984(n)+A144706(n)-A029651(n)` -/
def P11620538429521070859.Spec : Prop :=
  ∀ n, P11620538429521070859.a n = A029609 n

end A029609

/-! ## A029609.P10336096349981564362

`A000984(n)+A100320(n)-A088218(n)`
-/

namespace A029609.P10336096349981564362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A100320 n - A088218 n)

end

end A029609.P10336096349981564362

namespace A029609

/-- `A000984(n)+A100320(n)-A088218(n)` -/
def P10336096349981564362.Spec : Prop :=
  ∀ n, P10336096349981564362.a n = A029609 n

end A029609

/-! ## A029609.P13276571887260477441

`A088218(n)+A144706(n)-A000984(n)`
-/

namespace A029609.P13276571887260477441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 n + (A144706 n - A000984 n)

end

end A029609.P13276571887260477441

namespace A029609

/-- `A088218(n)+A144706(n)-A000984(n)` -/
def P13276571887260477441.Spec : Prop :=
  ∀ n, P13276571887260477441.a n = A029609 n

end A029609

/-! ## A029609.P10266663243722344489

`A068875(n)+A165205(n)-A000108(n)`
-/

namespace A029609.P10266663243722344489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n + (A165205 n - A000108 n)

end

end A029609.P10266663243722344489

namespace A029609

/-- `A068875(n)+A165205(n)-A000108(n)` -/
def P10266663243722344489.Spec : Prop :=
  ∀ n, P10266663243722344489.a n = A029609 n

end A029609

/-! ## A029609.P4284617130770454579

`A000984(n)+A146533(n)-A100320(n)`
-/

namespace A029609.P4284617130770454579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A146533 n - A100320 n)

end

end A029609.P4284617130770454579

namespace A029609

/-- `A000984(n)+A146533(n)-A100320(n)` -/
def P4284617130770454579.Spec : Prop :=
  ∀ n, P4284617130770454579.a n = A029609 n

end A029609

/-!
# A029610: Numbers to the left of the central numbers of the (2,3)-Pascal triangle A029600.

The programs for A029610, the canonical program `A029610.P915263053335155690` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029610 has offset 0).

The definition of A029610 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029610.P915263053335155690

`A029628(n)-A008315(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029610

/-- `A029628(n)-A008315(n)` -/
def P915263053335155690.Spec : Prop :=
  ∀ n, P915263053335155690.a n = A029610 n

theorem P915263053335155690.correct : P915263053335155690.Spec := by
  intro n
  simp only [A029610]

end A029610

/-! ## A029610.P8245192387159389307

`A029644(n)+A014462(n+1)`
-/

namespace A029610.P8245192387159389307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029644 n + A014462 (n + 1)

end

end A029610.P8245192387159389307

namespace A029610

/-- `A029644(n)+A014462(n+1)` -/
def P8245192387159389307.Spec : Prop :=
  ∀ n, P8245192387159389307.a n = A029610 n

/-- Found by the tactic `unfold_references`. -/
theorem P8245192387159389307.correct : P8245192387159389307.Spec := by
  intro n
  simp only [A029610, Nat.add_sub_cancel, A029610.P8245192387159389307.a, A029610.P915263053335155690.a, A008315, A008315.P15103667333557069867.a, A014462, A014462.P14691259310245244798.a, A029628, A029628.P6623095559692305680.a, A029644, A029644.P14451125049666601969.a, A000267, A000267.P8737011026442136894.a, A034868, A034868.P12965043593595847904.a, A055087, A055087.P7292023998189211287.a, A055086, A055086.P18168198331367643999.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029610

/-! ## A029610.P4233257124491876795

`A029600(eq[0, A107131(n)])`
-/

namespace A029610.P4233257124491876795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029610.P4233257124491876795

namespace A029610

/-- `A029600(eq[0, A107131(n)])` -/
def P4233257124491876795.Spec : Prop :=
  ∀ n, P4233257124491876795.a n = A029610 n

end A029610

/-! ## A029610.P15298607370215961688

`A029600(eq[0, A026729(n)])`
-/

namespace A029610.P15298607370215961688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029610.P15298607370215961688

namespace A029610

/-- `A029600(eq[0, A026729(n)])` -/
def P15298607370215961688.Spec : Prop :=
  ∀ n, P15298607370215961688.a n = A029610 n

end A029610

/-! ## A029610.P3498850374239636655

`A029603(A274427(n+1))`
-/

namespace A029610.P3498850374239636655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029603 (A274427 (n + 1)).toNat

end

end A029610.P3498850374239636655

namespace A029610

/-- `A029603(A274427(n+1))` -/
def P3498850374239636655.Spec : Prop :=
  ∀ n, P3498850374239636655.a n = A029610 n

end A029610

/-!
# A029611: Numbers to the left of the central elements of the (2,3)-Pascal triangle A029600 that are different from 2.

The programs for A029611, the canonical program `A029611.P3448334878151110243` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029611 has offset 0).

The definition of A029611 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029611.P18164936995130805825

`A029645(n)+A014463(n+1)`
-/

namespace A029611.P18164936995130805825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029645 n + A014463 (n + 1)

end

end A029611.P18164936995130805825

namespace A029611

/-- `A029645(n)+A014463(n+1)` -/
def P18164936995130805825.Spec : Prop :=
  ∀ n, P18164936995130805825.a n = A029611 n

/-- Found by the tactic `unfold_references`. -/
theorem P18164936995130805825.correct : P18164936995130805825.Spec := by
  intro n
  simp only [A029611, Nat.add_sub_cancel, A029611.P18164936995130805825.a, A029611.P3448334878151110243.a, A000037, A000037.P3199287792184117507.a, A014462, A014462.P14691259310245244798.a, A014463, A014463.P16967897045246173623.a, A029645, A029645.P11204956944610452439.a, A000267, A000267.P8737011026442136894.a, A055087, A055087.P7292023998189211287.a, A080037, A080037.P7803047585790766488.a, A049068, A049068.P6609318107156725997.a, A240025, A240025.P6086676864116806394.a, A000007, A000007.P6599383543502402472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029611

/-! ## A029611.P3448334878151110243

`A014462(A000037(n+1))+2*A014463(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029611

/-- `A014462(A000037(n+1))+2*A014463(n+1)` -/
def P3448334878151110243.Spec : Prop :=
  ∀ n, P3448334878151110243.a n = A029611 n

theorem P3448334878151110243.correct : P3448334878151110243.Spec := by
  intro n
  simp only [A029611]

end A029611

/-! ## A029611.P2924496849956679321

`A029610(A049068(1+n))`
-/

namespace A029611.P2924496849956679321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 (A049068 (1 + n)).toNat

end

end A029611.P2924496849956679321

namespace A029611

/-- `A029610(A049068(1+n))` -/
def P2924496849956679321.Spec : Prop :=
  ∀ n, P2924496849956679321.a n = A029611 n

end A029611

/-! ## A029611.P11057944056676595077

`A029600(eq[0, A100218(n)])`
-/

namespace A029611.P11057944056676595077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029611.P11057944056676595077

namespace A029611

/-- `A029600(eq[0, A100218(n)])` -/
def P11057944056676595077.Spec : Prop :=
  ∀ n, P11057944056676595077.a n = A029611 n

end A029611

/-! ## A029611.P17785252525311394307

`filter[A029610(n), A347523(#)]`
-/

namespace A029611.P17785252525311394307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A029611.P17785252525311394307

namespace A029611

/-- `filter[A029610(n), A347523(#)]` -/
def P17785252525311394307.Spec : Prop :=
  ∀ n, P17785252525311394307.a n = A029611 n

end A029611

/-!
# A029612: Odd numbers to the left of the central elements of the (2,3)-Pascal triangle A029600.

The programs for A029612, the canonical program `A029612.P8705984013740246466` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029612 has offset 0).

The definition of A029612 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1873 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029612.P8705984013740246466

`A029611(eq[1, A029611(n)%2])`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A029612

/-- `A029611(eq[1, A029611(n)%2])` -/
def P8705984013740246466.Spec : Prop :=
  ∀ n, P8705984013740246466.a n = A029612 n

theorem P8705984013740246466.correct : P8705984013740246466.Spec := by
  intro n
  simp only [A029612]

end A029612

/-! ## A029612.P9309826539020450445

`filter[A029610(n), A000035(#)]`
-/

namespace A029612.P9309826539020450445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029612.P9309826539020450445

namespace A029612

/-- `filter[A029610(n), A000035(#)]` -/
def P9309826539020450445.Spec : Prop :=
  ∀ n, P9309826539020450445.a n = A029612 n

end A029612

/-! ## A029612.P2793777973802077826

`filter[A029611(n), A000035(#)]`
-/

namespace A029612.P2793777973802077826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029612.P2793777973802077826

namespace A029612

/-- `filter[A029611(n), A000035(#)]` -/
def P2793777973802077826.Spec : Prop :=
  ∀ n, P2793777973802077826.a n = A029612 n

end A029612

/-! ## A029612.P17586874419586418695

`filter[A029610(n), A266070(#)]`
-/

namespace A029612.P17586874419586418695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029612.P17586874419586418695

namespace A029612

/-- `filter[A029610(n), A266070(#)]` -/
def P17586874419586418695.Spec : Prop :=
  ∀ n, P17586874419586418695.a n = A029612 n

end A029612

/-! ## A029612.P8335025277223677431

`filter[A029611(n), A266070(#)]`
-/

namespace A029612.P8335025277223677431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029612.P8335025277223677431

namespace A029612

/-- `filter[A029611(n), A266070(#)]` -/
def P8335025277223677431.Spec : Prop :=
  ∀ n, P8335025277223677431.a n = A029612 n

end A029612

/-!
# A029613: Even numbers (not equal to 2) to the left of the central elements of the (2,3)-Pascal triangle A029600.

The programs for A029613, the canonical program `A029613.P17038310175041813873` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029613 has offset 0).

The definition of A029613 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8127 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029613.P1822411030839807958

`2*A051435(n)`
-/

namespace A029613.P1822411030839807958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051435 n

end

end A029613.P1822411030839807958

namespace A029613

/-- `2*A051435(n)` -/
def P1822411030839807958.Spec : Prop :=
  ∀ n, P1822411030839807958.a n = A029613 n

end A029613

/-! ## A029613.P15970204746461020139

`A051435(lcm(n, A033999(n)))+A051435(n)`
-/

namespace A029613.P15970204746461020139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051435 (Int.lcm (n : ℤ) (A033999 n)) + A051435 n

end

end A029613.P15970204746461020139

namespace A029613

/-- `A051435(lcm(n, A033999(n)))+A051435(n)` -/
def P15970204746461020139.Spec : Prop :=
  ∀ n, P15970204746461020139.a n = A029613 n

end A029613

/-! ## A029613.P17038310175041813873

`A029611(eq[0, and(1, A029611(n))])`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A029613

/-- `A029611(eq[0, and(1, A029611(n))])` -/
def P17038310175041813873.Spec : Prop :=
  ∀ n, P17038310175041813873.a n = A029613 n

theorem P17038310175041813873.correct : P17038310175041813873.Spec := by
  intro n
  simp only [A029613]

end A029613

/-! ## A029613.P11641549047514163258

`A051435(n)+A051435(n)%A252641(n+1)`
-/

namespace A029613.P11641549047514163258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051435 n + Int.tmod (A051435 n) (A252641 (n + 1))

end

end A029613.P11641549047514163258

namespace A029613

/-- `A051435(n)+A051435(n)%A252641(n+1)` -/
def P11641549047514163258.Spec : Prop :=
  ∀ n, P11641549047514163258.a n = A029613 n

end A029613

/-! ## A029613.P4650102030078737911

`A004277(A051435(n))`
-/

namespace A029613.P4650102030078737911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A051435 n).toNat

end

end A029613.P4650102030078737911

namespace A029613

/-- `A004277(A051435(n))` -/
def P4650102030078737911.Spec : Prop :=
  ∀ n, P4650102030078737911.a n = A029613 n

end A029613

/-!
# A029614: Numbers to the right of the central elements of the (2,3)-Pascal triangle A029600.

The programs for A029614, the canonical program `A029614.P3750468161563103685` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029614 has offset 0).

The definition of A029614 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029614.P3750468161563103685

`A029632(n)+A008313(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A029614

/-- `A029632(n)+A008313(n)` -/
def P3750468161563103685.Spec : Prop :=
  ∀ n, P3750468161563103685.a n = A029614 n

theorem P3750468161563103685.correct : P3750468161563103685.Spec := by
  intro n
  simp only [A029614]

end A029614

/-! ## A029614.P8389906542947500325

`A034869(n)+A028330(n)`
-/

namespace A029614.P8389906542947500325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034869 n + A028330 n

end

end A029614.P8389906542947500325

namespace A029614

/-- `A034869(n)+A028330(n)` -/
def P8389906542947500325.Spec : Prop :=
  ∀ n, P8389906542947500325.a n = A029614 n

end A029614

/-! ## A029614.P12445459957315192139

`A029648(n)+A014413(n+1)`
-/

namespace A029614.P12445459957315192139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029648 n + A014413 (n + 1)

end

end A029614.P12445459957315192139

namespace A029614

/-- `A029648(n)+A014413(n+1)` -/
def P12445459957315192139.Spec : Prop :=
  ∀ n, P12445459957315192139.a n = A029614 n

/-- Found by the tactic `unfold_references`. -/
theorem P12445459957315192139.correct : P12445459957315192139.Spec := by
  intro n
  simp only [A029614, Nat.add_sub_cancel, A029614.P12445459957315192139.a, A029614.P3750468161563103685.a, A008313, A008313.P7466062722273303324.a, A014413, A014413.P15091523655481802005.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A029648, A029648.P5252646046348079995.a, A008311, A008311.P16507071146551103518.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A029666, A029666.P12567084913895410295.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A000267, A000267.P8737011026442136894.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A082375, A082375.P11690082017939293058.a, A161680, A161680.P17206074215489759881.a, A206735, A206735.P15606171917528502899.a, A322832, A322832.P4257575422464920388.a, A000034, A000034.P10773112074177680709.a, A007318, A007318.P11755526479805562006.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A073424, A073424.P15285082429945185433.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029614

/-! ## A029614.P9277578769327961710

`A029666(n)+2*A034869(n)`
-/

namespace A029614.P9277578769327961710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029666 n + 2 * A034869 n

end

end A029614.P9277578769327961710

namespace A029614

/-- `A029666(n)+2*A034869(n)` -/
def P9277578769327961710.Spec : Prop :=
  ∀ n, P9277578769327961710.a n = A029614 n

end A029614

/-! ## A029614.P9740261566493104497

`2*A028330(n)-A029666(n)`
-/

namespace A029614.P9740261566493104497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028330 n - A029666 n

end

end A029614.P9740261566493104497

namespace A029614

/-- `2*A028330(n)-A029666(n)` -/
def P9740261566493104497.Spec : Prop :=
  ∀ n, P9740261566493104497.a n = A029614 n

end A029614

/-! ## A029614.P13245603009399036783

`2*A029648(n)-A034869(n)`
-/

namespace A029614.P13245603009399036783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029648 n - A034869 n

end

end A029614.P13245603009399036783

namespace A029614

/-- `2*A029648(n)-A034869(n)` -/
def P13245603009399036783.Spec : Prop :=
  ∀ n, P13245603009399036783.a n = A029614 n

end A029614

/-! ## A029614.P11159304991337436042

`A034869(n)+2*A014413(n+1)`
-/

namespace A029614.P11159304991337436042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034869 n + 2 * A014413 (n + 1)

end

end A029614.P11159304991337436042

namespace A029614

/-- `A034869(n)+2*A014413(n+1)` -/
def P11159304991337436042.Spec : Prop :=
  ∀ n, P11159304991337436042.a n = A029614 n

end A029614

/-! ## A029614.P18432665957454592551

`A029600(eq[0, A052553(n)])`
-/

namespace A029614.P18432665957454592551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029614.P18432665957454592551

namespace A029614

/-- `A029600(eq[0, A052553(n)])` -/
def P18432665957454592551.Spec : Prop :=
  ∀ n, P18432665957454592551.a n = A029614 n

end A029614

/-! ## A029614.P17691145939903531338

`A029628(A271647(n+2))`
-/

namespace A029614.P17691145939903531338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029628 (A271647 (n + 2)).toNat

end

end A029614.P17691145939903531338

namespace A029614

/-- `A029628(A271647(n+2))` -/
def P17691145939903531338.Spec : Prop :=
  ∀ n, P17691145939903531338.a n = A029614 n

end A029614

/-!
# A029615: Numbers to the right of the central elements of the (2,3)-Pascal triangle A029600 that are different from 3.

The programs for A029615, the canonical program `A029615.P6413097162909646570` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029615 has offset 1).

The definition of A029615 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029615.P12026308802391411030

`A029649(n)+A014411(n+1)`
-/

namespace A029615.P12026308802391411030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029649 n + A014411 (n + 1)

end

end A029615.P12026308802391411030

namespace A029615

/-- `A029649(n)+A014411(n+1)` -/
def P12026308802391411030.Spec : Prop :=
  ∀ n, P12026308802391411030.a n = A029615 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12026308802391411030.correct : P12026308802391411030.Spec := by
  intro n
  simp only [A029615, Nat.add_sub_cancel, A029615.P12026308802391411030.a, A029615.P6413097162909646570.a, A014411, A014411.P10381451059067802495.f1, A014411.P10381451059067802495.f2, A014411.P10381451059067802495.a, A029649, A029649.P9567198299936449511.a, A029663, A029663.P14112828887232245740.a, A008311, A008311.P16507071146551103518.a, A029633, A029633.P3103712161572054441.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A082375, A082375.P11690082017939293058.a, A183569, A183569.P5499308566454369165.a, A000034, A000034.P10773112074177680709.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029615

/-! ## A029615.P6413097162909646570

`4*A014411(n+1)-A029663(n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A029615

/-- `4*A014411(n+1)-A029663(n)` -/
def P6413097162909646570.Spec : Prop :=
  ∀ n, P6413097162909646570.a n = A029615 (n + 1)

theorem P6413097162909646570.correct : P6413097162909646570.Spec := by
  intro n
  simp only [A029615, Nat.add_sub_cancel]

end A029615

/-! ## A029615.P16204517722046570696

`A029614(A183569(1+n))`
-/

namespace A029615.P16204517722046570696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 (A183569 (1 + n)).toNat

end

end A029615.P16204517722046570696

namespace A029615

/-- `A029614(A183569(1+n))` -/
def P16204517722046570696.Spec : Prop :=
  ∀ n, P16204517722046570696.a n = A029615 (n + 1)

end A029615

/-! ## A029615.P10379082259038824764

`A029600(lt[2, A238160(n)])`
-/

namespace A029615.P10379082259038824764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238160 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029615.P10379082259038824764

namespace A029615

/-- `A029600(lt[2, A238160(n)])` -/
def P10379082259038824764.Spec : Prop :=
  ∀ n, P10379082259038824764.a n = A029615 (n + 1)

end A029615

/-! ## A029615.P13925656619454831836

`A249757(eq[0, A026794(n+1)])`
-/

namespace A029615.P13925656619454831836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249757 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029615.P13925656619454831836

namespace A029615

/-- `A249757(eq[0, A026794(n+1)])` -/
def P13925656619454831836.Spec : Prop :=
  ∀ n, P13925656619454831836.a n = A029615 (n + 1)

end A029615

/-!
# A029616: Odd numbers to the right of the central elements of the (2,3)-Pascal triangle A029600.

The programs for A029616, the canonical program `A029616.P2041025544951566710` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029616 has offset 0).

The definition of A029616 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1861 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029616.P2041025544951566710

`A029614(eq[1, A029614(n)%2])`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A029616

/-- `A029614(eq[1, A029614(n)%2])` -/
def P2041025544951566710.Spec : Prop :=
  ∀ n, P2041025544951566710.a n = A029616 n

theorem P2041025544951566710.correct : P2041025544951566710.Spec := by
  intro n
  simp only [A029616]

end A029616

/-! ## A029616.P1699144336905203086

`filter[A029614(n), A324908(#)]`
-/

namespace A029616.P1699144336905203086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A029616.P1699144336905203086

namespace A029616

/-- `filter[A029614(n), A324908(#)]` -/
def P1699144336905203086.Spec : Prop :=
  ∀ n, P1699144336905203086.a n = A029616 n

end A029616

/-! ## A029616.P14680088396879161749

`filter[A029614(n), A000035(#)]`
-/

namespace A029616.P14680088396879161749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029616.P14680088396879161749

namespace A029616

/-- `filter[A029614(n), A000035(#)]` -/
def P14680088396879161749.Spec : Prop :=
  ∀ n, P14680088396879161749.a n = A029616 n

end A029616

/-! ## A029616.P14318406468912236760

`filter[A029614(n), A266070(#)]`
-/

namespace A029616.P14318406468912236760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029616.P14318406468912236760

namespace A029616

/-- `filter[A029614(n), A266070(#)]` -/
def P14318406468912236760.Spec : Prop :=
  ∀ n, P14318406468912236760.a n = A029616 n

end A029616

/-! ## A029616.P10254862066749640968

`filter[A029614(n), A266719(#)]`
-/

namespace A029616.P10254862066749640968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A029616.P10254862066749640968

namespace A029616

/-- `filter[A029614(n), A266719(#)]` -/
def P10254862066749640968.Spec : Prop :=
  ∀ n, P10254862066749640968.a n = A029616 n

end A029616

/-!
# A029617: Table read by rows: list of even numbers to the right of the central elements of the (2,3)-Pascal triangle A029600.

The programs for A029617, the canonical program `A029617.P8795002400070431540` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029617 has offset 0).

The definition of A029617 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029617.P8795002400070431540

`2*A051432(n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A029617

/-- `2*A051432(n)` -/
def P8795002400070431540.Spec : Prop :=
  ∀ n, P8795002400070431540.a n = A029617 n

theorem P8795002400070431540.correct : P8795002400070431540.Spec := by
  intro n
  simp only [A029617]

end A029617

/-! ## A029617.P381319565894410093

`A051432((n+n)/2)+A051432(n)`
-/

namespace A029617.P381319565894410093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051432 (SequenceMachineLib.roundAway ((n + n : ℚ) / 2)).toNat + A051432 n

end

end A029617.P381319565894410093

namespace A029617

/-- `A051432((n+n)/2)+A051432(n)` -/
def P381319565894410093.Spec : Prop :=
  ∀ n, P381319565894410093.a n = A029617 n

end A029617

/-! ## A029617.P15786687080493631349

`A029614(eq[0, A029614(n)%2])`
-/

namespace A029617.P15786687080493631349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029614 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029617.P15786687080493631349

namespace A029617

/-- `A029614(eq[0, A029614(n)%2])` -/
def P15786687080493631349.Spec : Prop :=
  ∀ n, P15786687080493631349.a n = A029617 n

end A029617

/-! ## A029617.P11039151436017412742

`A029605(lt[A029623(n), A029605(n)])`
-/

namespace A029617.P11039151436017412742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029623 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029617.P11039151436017412742

namespace A029617

/-- `A029605(lt[A029623(n), A029605(n)])` -/
def P11039151436017412742.Spec : Prop :=
  ∀ n, P11039151436017412742.a n = A029617 n

end A029617

/-! ## A029617.P3490547777963783363

`2*A051433(lt[A051455(n), A051433(n)])`
-/

namespace A029617.P3490547777963783363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051433 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051433 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029617.P3490547777963783363

namespace A029617

/-- `2*A051433(lt[A051455(n), A051433(n)])` -/
def P3490547777963783363.Spec : Prop :=
  ∀ n, P3490547777963783363.a n = A029617 n

end A029617

/-!
# A029618: Numbers in (3,2)-Pascal triangle (by row).

The programs for A029618, the canonical program `A029618.P10489059941068420010` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029618 has offset 0).

The definition of A029618 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029618.P10489059941068420010

`T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=3, a(2)=2`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029618

/-- `T(n-1,k-1)+T(n-1,k)` -/
def P10489059941068420010.Spec : Prop :=
  ∀ n, (P10489059941068420010.a n : ℤ) = A029618 n

theorem P10489059941068420010.correct : P10489059941068420010.Spec := by
  intro n
  simp only [A029618]

end A029618

/-! ## A029618.P8830936567949057062

`T(n-1,k)-floor(-T(n-1,k-1))` with `a(0)=1, a(1)=3, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A029618.P8830936567949057062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 2] fun n a =>
  SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n)

end

end A029618.P8830936567949057062

namespace A029618

/-- `T(n-1,k)-floor(-T(n-1,k-1))` -/
def P8830936567949057062.Spec : Prop :=
  ∀ n, P8830936567949057062.a n = A029618 n

end A029618

/-! ## A029618.P3364796815353195549

`abs(Δ[T(n-1,k)-T(n-1,k-1)])` with `a(0)=2, a(1)=1, a(2)=-2, a(3)=0`
-/

namespace A029618.P3364796815353195549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, -2, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A029618.P3364796815353195549

namespace A029618

/-- `abs(Δ[T(n-1,k)-T(n-1,k-1)])` -/
def P3364796815353195549.Spec : Prop :=
  ∀ n, P3364796815353195549.a n = A029618 n

end A029618

/-! ## A029618.P7220133685114388550

`T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))` with `a(0)=1, a(1)=3, a(2)=2`
-/

namespace A029618.P7220133685114388550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 2] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n)

end

end A029618.P7220133685114388550

namespace A029618

/-- `T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))` -/
def P7220133685114388550.Spec : Prop :=
  ∀ n, P7220133685114388550.a n = A029618 n

end A029618

/-! ## A029618.P17057452875085725379

`T(row(n)-1, col(n))+T(n-1,k-1)` with `a(0)=1, a(1)=3, a(2)=2`
-/

namespace A029618.P17057452875085725379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n

end

end A029618.P17057452875085725379

namespace A029618

/-- `T(row(n)-1, col(n))+T(n-1,k-1)` -/
def P17057452875085725379.Spec : Prop :=
  ∀ n, (P17057452875085725379.a n : ℤ) = A029618 n

end A029618

/-! ## A029618.P9146051050331872031

`A029600(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A029618.P9146051050331872031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A029618.P9146051050331872031

namespace A029618

/-- `A029600(row(n)*(row(n)+3)/2-col(n))` -/
def P9146051050331872031.Spec : Prop :=
  ∀ n, P9146051050331872031.a n = A029618 n

end A029618

/-! ## A029618.P16465042715346547371

`A037012(n)+A029600(n)`
-/

namespace A029618.P16465042715346547371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037012 n + A029600 n

end

end A029618.P16465042715346547371

namespace A029618

/-- `A037012(n)+A029600(n)` -/
def P16465042715346547371.Spec : Prop :=
  ∀ n, P16465042715346547371.a n = A029618 n

end A029618

/-! ## A029618.P4967905149243624863

`A093561(n)+A008482(n)`
-/

namespace A029618.P4967905149243624863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093561 n + A008482 n

end

end A029618.P4967905149243624863

namespace A029618

/-- `A093561(n)+A008482(n)` -/
def P4967905149243624863.Spec : Prop :=
  ∀ n, P4967905149243624863.a n = A029618 n

end A029618

/-! ## A029618.P8850851853088355111

`A029600(n)-A008482(n)`
-/

namespace A029618.P8850851853088355111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 n - A008482 n

end

end A029618.P8850851853088355111

namespace A029618

/-- `A029600(n)-A008482(n)` -/
def P8850851853088355111.Spec : Prop :=
  ∀ n, P8850851853088355111.a n = A029618 n

end A029618

/-! ## A029618.P14191518997419511205

`A093561(n)-A037012(n)`
-/

namespace A029618.P14191518997419511205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093561 n - A037012 n

end

end A029618.P14191518997419511205

namespace A029618

/-- `A093561(n)-A037012(n)` -/
def P14191518997419511205.Spec : Prop :=
  ∀ n, P14191518997419511205.a n = A029618 n

end A029618

/-! ## A029618.P14803173542377635609

`A134058(n)+A097805(n+1)`
-/

namespace A029618.P14803173542377635609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134058 n + A097805 (n + 1)

end

end A029618.P14803173542377635609

namespace A029618

/-- `A134058(n)+A097805(n+1)` -/
def P14803173542377635609.Spec : Prop :=
  ∀ n, P14803173542377635609.a n = A029618 n

end A029618

/-! ## A029618.P15547668261514403235

`A134059(n)-A097805(A028310(n))`
-/

namespace A029618.P15547668261514403235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134059 n - A097805 (A028310 n).toNat

end

end A029618.P15547668261514403235

namespace A029618

/-- `A134059(n)-A097805(A028310(n))` -/
def P15547668261514403235.Spec : Prop :=
  ∀ n, P15547668261514403235.a n = A029618 n

end A029618

/-! ## A029618.P11030485087972348390

`A007318(n)+A029653(n)-A000007(n)`
-/

namespace A029618.P11030485087972348390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A029653 n - A000007 n)

end

end A029618.P11030485087972348390

namespace A029618

/-- `A007318(n)+A029653(n)-A000007(n)` -/
def P11030485087972348390.Spec : Prop :=
  ∀ n, P11030485087972348390.a n = A029618 n

end A029618

/-! ## A029618.P16298083719731532161

`A071919(n)+A132200(n)-A134058(n)`
-/

namespace A029618.P16298083719731532161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 n + (A132200 n - A134058 n)

end

end A029618.P16298083719731532161

namespace A029618

/-- `A071919(n)+A132200(n)-A134058(n)` -/
def P16298083719731532161.Spec : Prop :=
  ∀ n, P16298083719731532161.a n = A029618 n

end A029618

/-! ## A029618.P4506068154790548633

`A029653(n)+A007318(n)-A019590(n+2)`
-/

namespace A029618.P4506068154790548633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 n + A007318 n - A019590 (n + 2)

end

end A029618.P4506068154790548633

namespace A029618

/-- `A029653(n)+A007318(n)-A019590(n+2)` -/
def P4506068154790548633.Spec : Prop :=
  ∀ n, P4506068154790548633.a n = A029618 n

end A029618

/-! ## A029618.P6668196317419495206

`A097805(n+1)+A004277(A007318(n))-A019590(n+2)`
-/

namespace A029618.P6668196317419495206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (n + 1) + A004277 (A007318 n).toNat - A019590 (n + 2)

end

end A029618.P6668196317419495206

namespace A029618

/-- `A097805(n+1)+A004277(A007318(n))-A019590(n+2)` -/
def P6668196317419495206.Spec : Prop :=
  ∀ n, P6668196317419495206.a n = A029618 n

end A029618

/-! ## A029618.P7695643935019179994

`A097805(n+1)+A004277(A014473(n)+1)-A019590(n+2)`
-/

namespace A029618.P7695643935019179994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (n + 1) + A004277 (A014473 n + 1).toNat - A019590 (n + 2)

end

end A029618.P7695643935019179994

namespace A029618

/-- `A097805(n+1)+A004277(A014473(n)+1)-A019590(n+2)` -/
def P7695643935019179994.Spec : Prop :=
  ∀ n, P7695643935019179994.a n = A029618 n

end A029618

/-!
# A029620: Numbers in (3,2)-Pascal triangle A029618 that are different from 2.

The programs for A029620, the canonical program `A029620.P15826279049411047125` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029620 has offset 0).

The definition of A029620 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9861 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029620.P15826279049411047125

`A029618(comp[∑[2+n]])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029620

/-- `A029618(comp[∑[2+n]])` -/
def P15826279049411047125.Spec : Prop :=
  ∀ n, P15826279049411047125.a n = A029620 n

theorem P15826279049411047125.correct : P15826279049411047125.Spec := by
  intro n
  simp only [A029620]

end A029620

/-!
# A029621: Numbers in (3,2)-Pascal triangle A029618 that are different from 3.

The programs for A029621, the canonical program `A029621.P3765941121051379767` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029621 has offset 0).

The definition of A029621 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029621.P3765941121051379767

`2*A029655(n)-A206735(n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029621

/-- `2*A029655(n)-A206735(n)` -/
def P3765941121051379767.Spec : Prop :=
  ∀ n, P3765941121051379767.a n = A029621 n

theorem P3765941121051379767.correct : P3765941121051379767.Spec := by
  intro n
  simp only [A029621]

end A029621

/-! ## A029621.P10917840127470371152

`A029618(comp[∑[1+n]])`
-/

namespace A029621.P10917840127470371152
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A029621.P10917840127470371152

namespace A029621

/-- `A029618(comp[∑[1+n]])` -/
def P10917840127470371152.Spec : Prop :=
  ∀ n, P10917840127470371152.a n = A029621 n

end A029621

/-! ## A029621.P16027873328635306983

`A004277(A029655(n))-A206735(n)`
-/

namespace A029621.P16027873328635306983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A029655 n).toNat - A206735 n

end

end A029621.P16027873328635306983

namespace A029621

/-- `A004277(A029655(n))-A206735(n)` -/
def P16027873328635306983.Spec : Prop :=
  ∀ n, P16027873328635306983.a n = A029621 n

end A029621

/-! ## A029621.P12073138814390750321

`A124459(A080036(n))-floor(acot(n))`
-/

namespace A029621.P12073138814390750321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124459 (A080036 n).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A029621.P12073138814390750321

namespace A029621

/-- `A124459(A080036(n))-floor(acot(n))` -/
def P12073138814390750321.Spec : Prop :=
  ∀ n, P12073138814390750321.a n = A029621 n

end A029621

/-! ## A029621.P13164639239619961465

`A124459(A080036(n))/gcd(2, A000040(n+1))`
-/

namespace A029621.P13164639239619961465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124459 (A080036 n).toNat : ℚ) / (Int.gcd 2 (A000040 (n + 1)) : ℚ)

end

end A029621.P13164639239619961465

namespace A029621

/-- `A124459(A080036(n))/gcd(2, A000040(n+1))` -/
def P13164639239619961465.Spec : Prop :=
  ∀ n, P13164639239619961465.a n = (A029621 n : ℚ)

end A029621

/-!
# A029622: Odd numbers in (3,2)-Pascal triangle A029618.

The programs for A029622, the canonical program `A029622.P9868972626384502285` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029622 has offset 0).

The definition of A029622 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8312 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029622.P9868972626384502285

`filter[T(n-1,k)+T(n-1,k-1), #%2]` with `a(0)=1, a(1)=3, a(2)=2`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029622

/-- `filter[T(n-1,k)+T(n-1,k-1), #%2]` -/
def P9868972626384502285.Spec : Prop :=
  ∀ n, (P9868972626384502285.a n : ℤ) = A029622 n

theorem P9868972626384502285.correct : P9868972626384502285.Spec := by
  intro n
  simp only [A029622]

end A029622

/-! ## A029622.P170867044904776595

`A029618(eq[1, A290452(n)])`
-/

namespace A029622.P170867044904776595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029622.P170867044904776595

namespace A029622

/-- `A029618(eq[1, A290452(n)])` -/
def P170867044904776595.Spec : Prop :=
  ∀ n, P170867044904776595.a n = A029622 n

end A029622

/-! ## A029622.P9468239070837209414

`filter[A029618(n), A000035(#)]`
-/

namespace A029622.P9468239070837209414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029622.P9468239070837209414

namespace A029622

/-- `filter[A029618(n), A000035(#)]` -/
def P9468239070837209414.Spec : Prop :=
  ∀ n, P9468239070837209414.a n = A029622 n

end A029622

/-! ## A029622.P6333211775600094753

`filter[A029620(n), A000035(#)]`
-/

namespace A029622.P6333211775600094753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029622.P6333211775600094753

namespace A029622

/-- `filter[A029620(n), A000035(#)]` -/
def P6333211775600094753.Spec : Prop :=
  ∀ n, P6333211775600094753.a n = A029622 n

end A029622

/-! ## A029622.P16531781184059520126

`filter[A029620(n), A267256(#)]`
-/

namespace A029622.P16531781184059520126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A029622.P16531781184059520126

namespace A029622

/-- `filter[A029620(n), A267256(#)]` -/
def P16531781184059520126.Spec : Prop :=
  ∀ n, P16531781184059520126.a n = A029622 n

end A029622

/-!
# A029623: Even numbers in (3,2)-Pascal triangle A029618.

The programs for A029623, the canonical program `A029623.P1139078058547370155` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029623 has offset 0).

The definition of A029623 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7728 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029623.P16262190027863720463

`2*A051455(n)`
-/

namespace A029623.P16262190027863720463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051455 n

end

end A029623.P16262190027863720463

namespace A029623

/-- `2*A051455(n)` -/
def P16262190027863720463.Spec : Prop :=
  ∀ n, P16262190027863720463.a n = A029623 n

end A029623

/-! ## A029623.P13271878516039125956

`A051455(A028310(n))+A051455(n)`
-/

namespace A029623.P13271878516039125956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 (A028310 n).toNat + A051455 n

end

end A029623.P13271878516039125956

namespace A029623

/-- `A051455(A028310(n))+A051455(n)` -/
def P13271878516039125956.Spec : Prop :=
  ∀ n, P13271878516039125956.a n = A029623 n

end A029623

/-! ## A029623.P15341610618895653005

`A051455(A000007(n)+n)+A051455(n)`
-/

namespace A029623.P15341610618895653005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 (A000007 n + (n : ℤ)).toNat + A051455 n

end

end A029623.P15341610618895653005

namespace A029623

/-- `A051455(A000007(n)+n)+A051455(n)` -/
def P15341610618895653005.Spec : Prop :=
  ∀ n, P15341610618895653005.a n = A029623 n

end A029623

/-! ## A029623.P4116920374664929341

`A051455(gcd(n, A066393(n)))+A051455(n)`
-/

namespace A029623.P4116920374664929341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 (Int.gcd (n : ℤ) (A066393 n)) + A051455 n

end

end A029623.P4116920374664929341

namespace A029623

/-- `A051455(gcd(n, A066393(n)))+A051455(n)` -/
def P4116920374664929341.Spec : Prop :=
  ∀ n, P4116920374664929341.a n = A029623 n

end A029623

/-! ## A029623.P1139078058547370155

`A029618(eq[0, (T(n-1,k-1)+T(n-1,k))%2])` with `a(0)=2, a(1)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029623

/-- `A029618(eq[0, (T(n-1,k-1)+T(n-1,k))%2])` -/
def P1139078058547370155.Spec : Prop :=
  ∀ n, P1139078058547370155.a n = A029623 n

theorem P1139078058547370155.correct : P1139078058547370155.Spec := by
  intro n
  simp only [A029623]

end A029623

/-! ## A029623.P8240003134248923136

`A051455(A004524(n+1+n))+A051455(n)`
-/

namespace A029623.P8240003134248923136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 (A004524 (n + 1 + n)).toNat + A051455 n

end

end A029623.P8240003134248923136

namespace A029623

/-- `A051455(A004524(n+1+n))+A051455(n)` -/
def P8240003134248923136.Spec : Prop :=
  ∀ n, P8240003134248923136.a n = A029623 n

end A029623

/-! ## A029623.P13302027936366272961

`A051455(n)+A051455(n)%A251682(n+1)`
-/

namespace A029623.P13302027936366272961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n + Int.tmod (A051455 n) (A251682 (n + 1))

end

end A029623.P13302027936366272961

namespace A029623

/-- `A051455(n)+A051455(n)%A251682(n+1)` -/
def P13302027936366272961.Spec : Prop :=
  ∀ n, P13302027936366272961.a n = A029623 n

end A029623

/-! ## A029623.P5088643970212364121

`A004277(A051455(n))`
-/

namespace A029623.P5088643970212364121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A051455 n).toNat

end

end A029623.P5088643970212364121

namespace A029623

/-- `A004277(A051455(n))` -/
def P5088643970212364121.Spec : Prop :=
  ∀ n, P5088643970212364121.a n = A029623 n

end A029623

/-! ## A029623.P10031314456355230617

`filter[A029618(n), A059841(#)]`
-/

namespace A029623.P10031314456355230617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029623.P10031314456355230617

namespace A029623

/-- `filter[A029618(n), A059841(#)]` -/
def P10031314456355230617.Spec : Prop :=
  ∀ n, P10031314456355230617.a n = A029623 n

end A029623

/-! ## A029623.P9288182852647142282

`filter[A029621(n), A059841(#)]`
-/

namespace A029623.P9288182852647142282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029623.P9288182852647142282

namespace A029623

/-- `filter[A029621(n), A059841(#)]` -/
def P9288182852647142282.Spec : Prop :=
  ∀ n, P9288182852647142282.a n = A029623 n

end A029623

/-!
# A029624: Odd numbers in (3,2)-Pascal triangle A029618 that are different from 3.

The programs for A029624, the canonical program `A029624.P13598685353401142756` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029624 has offset 0).

The definition of A029624 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9473 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029624.P13598685353401142756

`A029622(lt[0, xor(3, A029622(n))])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029624

/-- `A029622(lt[0, xor(3, A029622(n))])` -/
def P13598685353401142756.Spec : Prop :=
  ∀ n, P13598685353401142756.a n = A029624 n

theorem P13598685353401142756.correct : P13598685353401142756.Spec := by
  intro n
  simp only [A029624]

end A029624

/-! ## A029624.P5288627184008902471

`A029622(comp[eq[3, A029622(n)]])`
-/

namespace A029624.P5288627184008902471
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029622 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029622 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A029624.P5288627184008902471

namespace A029624

/-- `A029622(comp[eq[3, A029622(n)]])` -/
def P5288627184008902471.Spec : Prop :=
  ∀ n, P5288627184008902471.a n = A029624 n

end A029624

/-! ## A029624.P2550742755271220516

`A029621(eq[1, A029621(n)%2])`
-/

namespace A029624.P2550742755271220516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029621 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029621 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029624.P2550742755271220516

namespace A029624

/-- `A029621(eq[1, A029621(n)%2])` -/
def P2550742755271220516.Spec : Prop :=
  ∀ n, P2550742755271220516.a n = A029624 n

end A029624

/-! ## A029624.P12364993721502884179

`A029618(eq[A130296(n+1), A290452(n)])`
-/

namespace A029624.P12364993721502884179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130296 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029624.P12364993721502884179

namespace A029624

/-- `A029618(eq[A130296(n+1), A290452(n)])` -/
def P12364993721502884179.Spec : Prop :=
  ∀ n, P12364993721502884179.a n = A029624 n

end A029624

/-! ## A029624.P7412618806513707134

`filter[A029621(n), A000035(#)]`
-/

namespace A029624.P7412618806513707134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029624.P7412618806513707134

namespace A029624

/-- `filter[A029621(n), A000035(#)]` -/
def P7412618806513707134.Spec : Prop :=
  ∀ n, P7412618806513707134.a n = A029624 n

end A029624

/-!
# A029625: Even numbers in (3,2)-Pascal triangle A029618 that are different from 2.

The programs for A029625, the canonical program `A029625.P12179155878587401406` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029625 has offset 0).

The definition of A029625 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029625.P1940483986307705875

`2*A051456(n)`
-/

namespace A029625.P1940483986307705875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051456 n

end

end A029625.P1940483986307705875

namespace A029625

/-- `2*A051456(n)` -/
def P1940483986307705875.Spec : Prop :=
  ∀ n, P1940483986307705875.a n = A029625 n

end A029625

/-! ## A029625.P1339169206162635559

`2*(A051468(n)+sqrt(A014727(n)))`
-/

namespace A029625.P1339169206162635559
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((A051468 n : ℝ) + Real.sqrt (A014727 n : ℝ))

end

end A029625.P1339169206162635559

namespace A029625

/-- `2*(A051468(n)+sqrt(A014727(n)))` -/
def P1339169206162635559.Spec : Prop :=
  ∀ n, P1339169206162635559.a n = (A029625 n : ℝ)

end A029625

/-! ## A029625.P12179155878587401406

`A029641(n)+2*A014428(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029625

/-- `A029641(n)+2*A014428(n+1)` -/
def P12179155878587401406.Spec : Prop :=
  ∀ n, P12179155878587401406.a n = A029625 n

theorem P12179155878587401406.correct : P12179155878587401406.Spec := by
  intro n
  simp only [A029625]

end A029625

/-! ## A029625.P17999818343222742962

`2*(A051468(n)+A014428(n+1))`
-/

namespace A029625.P17999818343222742962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051468 n + A014428 (n + 1))

end

end A029625.P17999818343222742962

namespace A029625

/-- `2*(A051468(n)+A014428(n+1))` -/
def P17999818343222742962.Spec : Prop :=
  ∀ n, P17999818343222742962.a n = A029625 n

end A029625

/-! ## A029625.P11777583935117893292

`A029623(lt[1, A051455(n)])`
-/

namespace A029625.P11777583935117893292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029623 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029625.P11777583935117893292

namespace A029625

/-- `A029623(lt[1, A051455(n)])` -/
def P11777583935117893292.Spec : Prop :=
  ∀ n, P11777583935117893292.a n = A029625 n

end A029625

/-! ## A029625.P4911433020681760165

`2*A051455(lt[1, A051455(n)])`
-/

namespace A029625.P4911433020681760165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051455 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029625.P4911433020681760165

namespace A029625

/-- `2*A051455(lt[1, A051455(n)])` -/
def P4911433020681760165.Spec : Prop :=
  ∀ n, P4911433020681760165.a n = A029625 n

end A029625

/-! ## A029625.P15966730492024071002

`A029641(n)+A028326(A268232(n+1))`
-/

namespace A029625.P15966730492024071002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029641 n + A028326 (A268232 (n + 1)).toNat

end

end A029625.P15966730492024071002

namespace A029625

/-- `A029641(n)+A028326(A268232(n+1))` -/
def P15966730492024071002.Spec : Prop :=
  ∀ n, P15966730492024071002.a n = A029625 n

end A029625

/-! ## A029625.P12481899645555961933

`2*(A051468(n)+A007318(A268232(n+1)))`
-/

namespace A029625.P12481899645555961933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051468 n + A007318 (A268232 (n + 1)).toNat)

end

end A029625.P12481899645555961933

namespace A029625

/-- `2*(A051468(n)+A007318(A268232(n+1)))` -/
def P12481899645555961933.Spec : Prop :=
  ∀ n, P12481899645555961933.a n = A029625 n

end A029625

/-! ## A029625.P12241414888779282031

`A029621(A268232(n+1))`
-/

namespace A029625.P12241414888779282031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029621 (A268232 (n + 1)).toNat

end

end A029625.P12241414888779282031

namespace A029625

/-- `A029621(A268232(n+1))` -/
def P12241414888779282031.Spec : Prop :=
  ∀ n, P12241414888779282031.a n = A029625 n

end A029625

/-! ## A029625.P10289126633286612916

`A029620(eq[0, A047999(n)]+1)`
-/

namespace A029625.P10289126633286612916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029620 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A029625.P10289126633286612916

namespace A029625

/-- `A029620(eq[0, A047999(n)]+1)` -/
def P10289126633286612916.Spec : Prop :=
  ∀ n, P10289126633286612916.a n = A029625 n

end A029625

/-!
# A029626: Distinct odd numbers in (3,2)-Pascal triangle A029618.

The programs for A029626, there is no canonical definition to state claims against.
-/

/-! ## A029626.P9441816627719354338

`A029619(lt[0, A029619(n)%2])`
-/

namespace A029626.P9441816627719354338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029619 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029619 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029626.P9441816627719354338

/-! ## A029626.P940677183823291100

`filter[A029619(n), A000035(#)]`
-/

namespace A029626.P940677183823291100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029626.P940677183823291100

/-!
# A029627: Even numbers to right of central numbers of the (3,2)-Pascal triangle A029618.

The programs for A029627, the canonical program `A029627.P13806716523934186134` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029627 has offset 0).

The definition of A029627 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029627.P13806716523934186134

`2*A051457(n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A029627

/-- `2*A051457(n)` -/
def P13806716523934186134.Spec : Prop :=
  ∀ n, P13806716523934186134.a n = A029627 n

theorem P13806716523934186134.correct : P13806716523934186134.Spec := by
  intro n
  simp only [A029627]

end A029627

/-! ## A029627.P819550313500807816

`A051457(char[1]+n)+A051457(n)`
-/

namespace A029627.P819550313500807816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051457 ((if ∃ j, f1 j = n then 1 else 0) + n) + A051457 n

end

end A029627.P819550313500807816

namespace A029627

/-- `A051457(char[1]+n)+A051457(n)` -/
def P819550313500807816.Spec : Prop :=
  ∀ n, P819550313500807816.a n = A029627 n

end A029627

/-! ## A029627.P12731963883811480111

`A051457(n)+lcm(A051457(n), A186035(n))`
-/

namespace A029627.P12731963883811480111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051457 n + (Int.lcm (A051457 n) (A186035 n) : ℤ)

end

end A029627.P12731963883811480111

namespace A029627

/-- `A051457(n)+lcm(A051457(n), A186035(n))` -/
def P12731963883811480111.Spec : Prop :=
  ∀ n, P12731963883811480111.a n = A029627 n

end A029627

/-! ## A029627.P2769330740709760907

`A029632(eq[2, gcd(2, A029632(n))])`
-/

namespace A029627.P2769330740709760907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A029632 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029632 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029627.P2769330740709760907

namespace A029627

/-- `A029632(eq[2, gcd(2, A029632(n))])` -/
def P2769330740709760907.Spec : Prop :=
  ∀ n, P2769330740709760907.a n = A029627 n

end A029627

/-! ## A029627.P2309181957147984056

`A029618(eq[2*A061896(n), A290452(n)])`
-/

namespace A029627.P2309181957147984056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A061896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029627.P2309181957147984056

namespace A029627

/-- `A029618(eq[2*A061896(n), A290452(n)])` -/
def P2309181957147984056.Spec : Prop :=
  ∀ n, P2309181957147984056.a n = A029627 n

end A029627

/-! ## A029627.P8804019838532112819

`A051457(n)+A051457(n)%A240266(n+1)`
-/

namespace A029627.P8804019838532112819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051457 n + Int.tmod (A051457 n) (A240266 (n + 1))

end

end A029627.P8804019838532112819

namespace A029627

/-- `A051457(n)+A051457(n)%A240266(n+1)` -/
def P8804019838532112819.Spec : Prop :=
  ∀ n, P8804019838532112819.a n = A029627 n

end A029627

/-! ## A029627.P17544221504567009348

`A051457(n)+A051457(n)^A014963(∑[n+1])`
-/

namespace A029627.P17544221504567009348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051457 n : ℚ) + (A051457 n : ℚ) ^ (A014963 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A029627.P17544221504567009348

namespace A029627

/-- `A051457(n)+A051457(n)^A014963(∑[n+1])` -/
def P17544221504567009348.Spec : Prop :=
  ∀ n, P17544221504567009348.a n = (A029627 n : ℚ)

end A029627

/-!
# A029628: Numbers to left of central numbers of the (3,2)-Pascal triangle A029618.

The programs for A029628, the canonical program `A029628.P6623095559692305680` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029628 has offset 0).

The definition of A029628 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029628.P7606700587094098565

`A029610(n)+A008315(n)`
-/

namespace A029628.P7606700587094098565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 n + A008315 n

end

end A029628.P7606700587094098565

namespace A029628

/-- `A029610(n)+A008315(n)` -/
def P7606700587094098565.Spec : Prop :=
  ∀ n, P7606700587094098565.a n = A029628 n

/-- Found by the tactic `unfold_references`. -/
theorem P7606700587094098565.correct : P7606700587094098565.Spec := by
  intro n
  simp only [A029628, Nat.add_sub_cancel, A029628.P7606700587094098565.a, A029628.P6623095559692305680.a, A008315, A008315.P15103667333557069867.a, A014462, A014462.P14691259310245244798.a, A029610, A029610.P915263053335155690.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029628

/-! ## A029628.P17609933978503691135

`A029662(n)+A014462(n+1)`
-/

namespace A029628.P17609933978503691135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029662 n + A014462 (n + 1)

end

end A029628.P17609933978503691135

namespace A029628

/-- `A029662(n)+A014462(n+1)` -/
def P17609933978503691135.Spec : Prop :=
  ∀ n, P17609933978503691135.a n = A029628 n

/-- Found by the tactic `unfold_references`. -/
theorem P17609933978503691135.correct : P17609933978503691135.Spec := by
  intro n
  simp only [A029628, Nat.add_sub_cancel, A029628.P17609933978503691135.a, A029628.P6623095559692305680.a, A014462, A014462.P14691259310245244798.a, A029662, A029662.P6655327354340354651.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A008315, A008315.P15103667333557069867.a, A029644, A029644.P14451125049666601969.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029628

/-! ## A029628.P10730161130374244686

`A029644(n)+2*A034868(n)`
-/

namespace A029628.P10730161130374244686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029644 n + 2 * A034868 n

end

end A029628.P10730161130374244686

namespace A029628

/-- `A029644(n)+2*A034868(n)` -/
def P10730161130374244686.Spec : Prop :=
  ∀ n, P10730161130374244686.a n = A029628 n

/-- Found by the tactic `unfold_references`. -/
theorem P10730161130374244686.correct : P10730161130374244686.Spec := by
  intro n
  simp only [A029628, Nat.add_sub_cancel, A029628.P10730161130374244686.a, A029628.P6623095559692305680.a, A014462, A014462.P14691259310245244798.a, A029644, A029644.P14451125049666601969.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029628

/-! ## A029628.P5247120615179121274

`2*A029662(n)-A034868(n)`
-/

namespace A029628.P5247120615179121274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029662 n - A034868 n

end

end A029628.P5247120615179121274

namespace A029628

/-- `2*A029662(n)-A034868(n)` -/
def P5247120615179121274.Spec : Prop :=
  ∀ n, P5247120615179121274.a n = A029628 n

/-- Found by the tactic `unfold_references`. -/
theorem P5247120615179121274.correct : P5247120615179121274.Spec := by
  intro n
  simp only [A029628, Nat.add_sub_cancel, A029628.P5247120615179121274.a, A029628.P6623095559692305680.a, A014462, A014462.P14691259310245244798.a, A029662, A029662.P6655327354340354651.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A008315, A008315.P15103667333557069867.a, A029644, A029644.P14451125049666601969.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029628

/-! ## A029628.P6623095559692305680

`A034868(n)+2*A014462(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029628

/-- `A034868(n)+2*A014462(n+1)` -/
def P6623095559692305680.Spec : Prop :=
  ∀ n, P6623095559692305680.a n = A029628 n

theorem P6623095559692305680.correct : P6623095559692305680.Spec := by
  intro n
  simp only [A029628]

end A029628

/-! ## A029628.P16290418297429486437

`A029618(eq[0, A026729(n)])`
-/

namespace A029628.P16290418297429486437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029628.P16290418297429486437

namespace A029628

/-- `A029618(eq[0, A026729(n)])` -/
def P16290418297429486437.Spec : Prop :=
  ∀ n, P16290418297429486437.a n = A029628 n

end A029628

/-! ## A029628.P14720948284779457815

`A029620(A274427(n+1))`
-/

namespace A029628.P14720948284779457815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029620 (A274427 (n + 1)).toNat

end

end A029628.P14720948284779457815

namespace A029628

/-- `A029620(A274427(n+1))` -/
def P14720948284779457815.Spec : Prop :=
  ∀ n, P14720948284779457815.a n = A029628 n

end A029628

/-!
# A029629: Numbers to left of central elements of the (3,2)-Pascal triangle A029618 that are different from 3.

The programs for A029629, the canonical program `A029629.P8253604627416425046` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029629 has offset 0).

The definition of A029629 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9801 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029629.P9650621738945235627

`A029667(n)+A014463(n+1)`
-/

namespace A029629.P9650621738945235627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029667 n + A014463 (n + 1)

end

end A029629.P9650621738945235627

namespace A029629

/-- `A029667(n)+A014463(n+1)` -/
def P9650621738945235627.Spec : Prop :=
  ∀ n, P9650621738945235627.a n = A029629 n

/-- Found by the tactic `unfold_references`. -/
theorem P9650621738945235627.correct : P9650621738945235627.Spec := by
  intro n
  simp only [A029629, Nat.add_sub_cancel, A029629.P9650621738945235627.a, A029629.P8253604627416425046.a, A014463, A014463.P16967897045246173623.a, A029628, A029628.P6623095559692305680.a, A029667, A029667.P12356662964523118376.a, A049068, A049068.P6609318107156725997.a, A000037, A000037.P3199287792184117507.a, A014462, A014462.P14691259310245244798.a, A034868, A034868.P12965043593595847904.a, A080037, A080037.P7803047585790766488.a, A000267, A000267.P8737011026442136894.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, A240025, A240025.P6086676864116806394.a, A000007, A000007.P6599383543502402472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029629

/-! ## A029629.P8253604627416425046

`A029628(A049068(1+n))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029629

/-- `A029628(A049068(1+n))` -/
def P8253604627416425046.Spec : Prop :=
  ∀ n, P8253604627416425046.a n = A029629 n

theorem P8253604627416425046.correct : P8253604627416425046.Spec := by
  intro n
  simp only [A029629]

end A029629

/-! ## A029629.P8297359136179393922

`A029618(eq[0, A100218(n)])`
-/

namespace A029629.P8297359136179393922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029629.P8297359136179393922

namespace A029629

/-- `A029618(eq[0, A100218(n)])` -/
def P8297359136179393922.Spec : Prop :=
  ∀ n, P8297359136179393922.a n = A029629 n

end A029629

/-! ## A029629.P5016161169608692109

`A029615(A271647(n+1))`
-/

namespace A029629.P5016161169608692109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029615 (A271647 (n + 1)).toNat

end

end A029629.P5016161169608692109

namespace A029629

/-- `A029615(A271647(n+1))` -/
def P5016161169608692109.Spec : Prop :=
  ∀ n, P5016161169608692109.a n = A029629 n

end A029629

/-! ## A029629.P2611752788362087454

`filter[A029628(n), A043545(#)]`
-/

namespace A029629.P2611752788362087454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A043545 (f1 j).toNat = 1) n)

end

end A029629.P2611752788362087454

namespace A029629

/-- `filter[A029628(n), A043545(#)]` -/
def P2611752788362087454.Spec : Prop :=
  ∀ n, P2611752788362087454.a n = A029629 n

end A029629

/-!
# A029630: Odd numbers to left of central elements of the (3,2)-Pascal triangle A029618.

The programs for A029630, the canonical program `A029630.P10151144225103094584` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029630 has offset 0).

The definition of A029630 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1861 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029630.P10151144225103094584

`A029628(eq[1, A130047(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029630

/-- `A029628(eq[1, A130047(n)])` -/
def P10151144225103094584.Spec : Prop :=
  ∀ n, P10151144225103094584.a n = A029630 n

theorem P10151144225103094584.correct : P10151144225103094584.Spec := by
  intro n
  simp only [A029630]

end A029630

/-! ## A029630.P1072510279996586458

`A029618(lt[A026729(n), A290452(n)])`
-/

namespace A029630.P1072510279996586458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029630.P1072510279996586458

namespace A029630

/-- `A029618(lt[A026729(n), A290452(n)])` -/
def P1072510279996586458.Spec : Prop :=
  ∀ n, P1072510279996586458.a n = A029630 n

end A029630

/-! ## A029630.P453487182495611413

`filter[A029628(n), A324908(#)]`
-/

namespace A029630.P453487182495611413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A029630.P453487182495611413

namespace A029630

/-- `filter[A029628(n), A324908(#)]` -/
def P453487182495611413.Spec : Prop :=
  ∀ n, P453487182495611413.a n = A029630 n

end A029630

/-! ## A029630.P16973262729691794943

`filter[A029628(n), A000035(#)]`
-/

namespace A029630.P16973262729691794943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029630.P16973262729691794943

namespace A029630

/-- `filter[A029628(n), A000035(#)]` -/
def P16973262729691794943.Spec : Prop :=
  ∀ n, P16973262729691794943.a n = A029630 n

end A029630

/-! ## A029630.P91583636587434036

`filter[A029628(n), A266070(#)]`
-/

namespace A029630.P91583636587434036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029630.P91583636587434036

namespace A029630

/-- `filter[A029628(n), A266070(#)]` -/
def P91583636587434036.Spec : Prop :=
  ∀ n, P91583636587434036.a n = A029630 n

end A029630

/-!
# A029631: Even numbers to left of central elements of the (3,2)-Pascal triangle A029618.

The programs for A029631, the canonical program `A029631.P17454013802700819155` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029631 has offset 0).

The definition of A029631 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8139 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029631.P1473802282150193656

`2*A051458(n)`
-/

namespace A029631.P1473802282150193656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051458 n

end

end A029631.P1473802282150193656

namespace A029631

/-- `2*A051458(n)` -/
def P1473802282150193656.Spec : Prop :=
  ∀ n, P1473802282150193656.a n = A029631 n

end A029631

/-! ## A029631.P4252809087733827075

`A051458((n+n)/2)+A051458(n)`
-/

namespace A029631.P4252809087733827075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051458 (SequenceMachineLib.roundAway ((n + n : ℚ) / 2)).toNat + A051458 n

end

end A029631.P4252809087733827075

namespace A029631

/-- `A051458((n+n)/2)+A051458(n)` -/
def P4252809087733827075.Spec : Prop :=
  ∀ n, P4252809087733827075.a n = A029631 n

end A029631

/-! ## A029631.P17454013802700819155

`A029628(eq[0, A130047(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029631

/-- `A029628(eq[0, A130047(n)])` -/
def P17454013802700819155.Spec : Prop :=
  ∀ n, P17454013802700819155.a n = A029631 n

theorem P17454013802700819155.correct : P17454013802700819155.Spec := by
  intro n
  simp only [A029631]

end A029631

/-! ## A029631.P17297123924363114545

`A029623(lt[A029605(n), A029623(n)])`
-/

namespace A029631.P17297123924363114545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029623 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029631.P17297123924363114545

namespace A029631

/-- `A029623(lt[A029605(n), A029623(n)])` -/
def P17297123924363114545.Spec : Prop :=
  ∀ n, P17297123924363114545.a n = A029631 n

end A029631

/-! ## A029631.P16386541580476151640

`2*A051455(lt[A051433(n), A051455(n)])`
-/

namespace A029631.P16386541580476151640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051433 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051455 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029631.P16386541580476151640

namespace A029631

/-- `2*A051455(lt[A051433(n), A051455(n)])` -/
def P16386541580476151640.Spec : Prop :=
  ∀ n, P16386541580476151640.a n = A029631 n

end A029631

/-!
# A029632: Numbers to right of central elements of the (3,2)-Pascal triangle A029618.

The programs for A029632, the canonical program `A029632.P1805722220011820677` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029632 has offset 0).

The definition of A029632 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5029 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029632.P18288583725248768609

`A029614(n)-A008313(n)`
-/

namespace A029632.P18288583725248768609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n - A008313 n

end

end A029632.P18288583725248768609

namespace A029632

/-- `A029614(n)-A008313(n)` -/
def P18288583725248768609.Spec : Prop :=
  ∀ n, P18288583725248768609.a n = A029632 n

/-- Found by the tactic `unfold_references`. -/
theorem P18288583725248768609.correct : P18288583725248768609.Spec := by
  intro n
  simp only [A029632, Nat.add_sub_cancel, A029632.P18288583725248768609.a, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A008313, A008313.P7466062722273303324.a, A029614, A029614.P3750468161563103685.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A008311, A008311.P16507071146551103518.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A206735, A206735.P15606171917528502899.a, A007318, A007318.P11755526479805562006.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A073424, A073424.P15285082429945185433.a, A082375, A082375.P11690082017939293058.a, A325191, A325191.P1948114789834443761.a, A000034, A000034.P10773112074177680709.a, A010054, A010054.P18347828677204923252.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A074909, A074909.P6402560185863182536.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029632

/-! ## A029632.P1423928616846324826

`A029666(n)+A014413(n+1)`
-/

namespace A029632.P1423928616846324826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029666 n + A014413 (n + 1)

end

end A029632.P1423928616846324826

namespace A029632

/-- `A029666(n)+A014413(n+1)` -/
def P1423928616846324826.Spec : Prop :=
  ∀ n, P1423928616846324826.a n = A029632 n

/-- Found by the tactic `unfold_references`. -/
theorem P1423928616846324826.correct : P1423928616846324826.Spec := by
  intro n
  simp only [A029632, Nat.add_sub_cancel, A029632.P1423928616846324826.a, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A014413, A014413.P15091523655481802005.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A029666, A029666.P12567084913895410295.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A206735, A206735.P15606171917528502899.a, A000267, A000267.P8737011026442136894.a, A007318, A007318.P11755526479805562006.a, A073424, A073424.P15285082429945185433.a, A161680, A161680.P17206074215489759881.a, A322832, A322832.P4257575422464920388.a, A325191, A325191.P1948114789834443761.a, A010054, A010054.P18347828677204923252.a, A074909, A074909.P6402560185863182536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029632

/-! ## A029632.P12196043969713947737

`A029666(n)+A028330(n)/2`
-/

namespace A029632.P12196043969713947737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029666 n : ℚ) + (A028330 n : ℚ) / 2

end

end A029632.P12196043969713947737

namespace A029632

/-- `A029666(n)+A028330(n)/2` -/
def P12196043969713947737.Spec : Prop :=
  ∀ n, P12196043969713947737.a n = (A029632 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12196043969713947737.correct : P12196043969713947737.Spec := by
  intro n
  simp only [A029632, Nat.add_sub_cancel, A029632.P12196043969713947737.a, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A028330, A028330.P6625420377303343371.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A029666, A029666.P12567084913895410295.a, A014413, A014413.P15091523655481802005.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A206735, A206735.P15606171917528502899.a, A007318, A007318.P11755526479805562006.a, A073424, A073424.P15285082429945185433.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A325191, A325191.P1948114789834443761.a, A000267, A000267.P8737011026442136894.a, A010054, A010054.P18347828677204923252.a, A074909, A074909.P6402560185863182536.a, A161680, A161680.P17206074215489759881.a, A322832, A322832.P4257575422464920388.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029632

/-! ## A029632.P3355092768371899484

`A014413(n+1)+A028330(n)-A034869(n)`
-/

namespace A029632.P3355092768371899484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014413 (n + 1) + (A028330 n - A034869 n)

end

end A029632.P3355092768371899484

namespace A029632

/-- `A014413(n+1)+A028330(n)-A034869(n)` -/
def P3355092768371899484.Spec : Prop :=
  ∀ n, P3355092768371899484.a n = A029632 n

/-- Found by the tactic `unfold_references`. -/
theorem P3355092768371899484.correct : P3355092768371899484.Spec := by
  intro n
  simp only [A029632, Nat.add_sub_cancel, A029632.P3355092768371899484.a, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A014413, A014413.P15091523655481802005.a, A028330, A028330.P6625420377303343371.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A034869, A034869.P2608600676671799699.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A029666, A029666.P12567084913895410295.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A206735, A206735.P15606171917528502899.a, A000267, A000267.P8737011026442136894.a, A007318, A007318.P11755526479805562006.a, A073424, A073424.P15285082429945185433.a, A161680, A161680.P17206074215489759881.a, A322832, A322832.P4257575422464920388.a, A325191, A325191.P1948114789834443761.a, A010054, A010054.P18347828677204923252.a, A074909, A074909.P6402560185863182536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029632

/-! ## A029632.P1805722220011820677

`A029621(lt[A029621(n), A029620(n)])`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A029632

/-- `A029621(lt[A029621(n), A029620(n)])` -/
def P1805722220011820677.Spec : Prop :=
  ∀ n, P1805722220011820677.a n = A029632 n

theorem P1805722220011820677.correct : P1805722220011820677.Spec := by
  intro n
  simp only [A029632]

end A029632

/-! ## A029632.P5090985231053960658

`A029618(eq[0, A052553(n)])`
-/

namespace A029632.P5090985231053960658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029632.P5090985231053960658

namespace A029632

/-- `A029618(eq[0, A052553(n)])` -/
def P5090985231053960658.Spec : Prop :=
  ∀ n, P5090985231053960658.a n = A029632 n

end A029632

/-! ## A029632.P7759890958961972359

`A029610(A271647(n+2))`
-/

namespace A029632.P7759890958961972359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 (A271647 (n + 2)).toNat

end

end A029632.P7759890958961972359

namespace A029632

/-- `A029610(A271647(n+2))` -/
def P7759890958961972359.Spec : Prop :=
  ∀ n, P7759890958961972359.a n = A029632 n

end A029632

/-!
# A029633: Numbers to right of central elements of the (3,2)-Pascal triangle A029618 that are different from 2.

The programs for A029633, the canonical program `A029633.P3103712161572054441` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029633 has offset 0).

The definition of A029633 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9801 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029633.P3247853760155173767

`A029663(n)+A014411(n+1)`
-/

namespace A029633.P3247853760155173767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029663 n + A014411 (n + 1)

end

end A029633.P3247853760155173767

namespace A029633

/-- `A029663(n)+A014411(n+1)` -/
def P3247853760155173767.Spec : Prop :=
  ∀ n, P3247853760155173767.a n = A029633 n

/-- Found by the tactic `unfold_references`. -/
theorem P3247853760155173767.correct : P3247853760155173767.Spec := by
  intro n
  simp only [A029633, Nat.add_sub_cancel, A029633.P3247853760155173767.a, A029633.P3103712161572054441.a, A014411, A014411.P10381451059067802495.f1, A014411.P10381451059067802495.f2, A014411.P10381451059067802495.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A029663, A029663.P14112828887232245740.a, A183569, A183569.P5499308566454369165.a, A008311, A008311.P16507071146551103518.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A082375, A082375.P11690082017939293058.a, A206735, A206735.P15606171917528502899.a, A000034, A000034.P10773112074177680709.a, A007318, A007318.P11755526479805562006.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A073424, A073424.P15285082429945185433.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029633

/-! ## A029633.P11595211964234132005

`4*A014411(1+n)-A029649(n)`
-/

namespace A029633.P11595211964234132005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A014411 (1 + n) - A029649 n

end

end A029633.P11595211964234132005

namespace A029633

/-- `4*A014411(1+n)-A029649(n)` -/
def P11595211964234132005.Spec : Prop :=
  ∀ n, P11595211964234132005.a n = A029633 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11595211964234132005.correct : P11595211964234132005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029633] [A029633.P11595211964234132005.a, A029633.P3103712161572054441.a] [A014411, A014411.P10381451059067802495.f1, A014411.P10381451059067802495.f2, A014411.P10381451059067802495.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A029649, A029649.P9567198299936449511.a, A183569, A183569.P5499308566454369165.a, A008311, A008311.P16507071146551103518.a, A029615, A029615.P6413097162909646570.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A029663, A029663.P14112828887232245740.a, A082375, A082375.P11690082017939293058.a, A206735, A206735.P15606171917528502899.a, A000034, A000034.P10773112074177680709.a, A007318, A007318.P11755526479805562006.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A073424, A073424.P15285082429945185433.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A325191, A325191.P1948114789834443761.a]

end A029633

/-! ## A029633.P14401209372885116230

`5*A014411(n+1)-A029615(n+1)`
-/

namespace A029633.P14401209372885116230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A014411 (n + 1) - A029615 (n + 1)

end

end A029633.P14401209372885116230

namespace A029633

/-- `5*A014411(n+1)-A029615(n+1)` -/
def P14401209372885116230.Spec : Prop :=
  ∀ n, P14401209372885116230.a n = A029633 n

/-- Found by the tactic `unfold_references`. -/
theorem P14401209372885116230.correct : P14401209372885116230.Spec := by
  intro n
  simp only [A029633, Nat.add_sub_cancel, A029633.P14401209372885116230.a, A029633.P3103712161572054441.a, A014411, A014411.P10381451059067802495.f1, A014411.P10381451059067802495.f2, A014411.P10381451059067802495.a, A029615, A029615.P6413097162909646570.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A183569, A183569.P5499308566454369165.a, A008311, A008311.P16507071146551103518.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A029663, A029663.P14112828887232245740.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A082375, A082375.P11690082017939293058.a, A206735, A206735.P15606171917528502899.a, A000034, A000034.P10773112074177680709.a, A007318, A007318.P11755526479805562006.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A073424, A073424.P15285082429945185433.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029633

/-! ## A029633.P15189351140367874400

`A029663(n)+A014413(A049068(n+1))`
-/

namespace A029633.P15189351140367874400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029663 n + A014413 (A049068 (n + 1)).toNat

end

end A029633.P15189351140367874400

namespace A029633

/-- `A029663(n)+A014413(A049068(n+1))` -/
def P15189351140367874400.Spec : Prop :=
  ∀ n, P15189351140367874400.a n = A029633 n

end A029633

/-! ## A029633.P16618255465245785317

`A029615(n+1)+A029663(n)-A029649(n)`
-/

namespace A029633.P16618255465245785317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029615 (n + 1) + (A029663 n - A029649 n)

end

end A029633.P16618255465245785317

namespace A029633

/-- `A029615(n+1)+A029663(n)-A029649(n)` -/
def P16618255465245785317.Spec : Prop :=
  ∀ n, P16618255465245785317.a n = A029633 n

/-- Found by the tactic `unfold_references`. -/
theorem P16618255465245785317.correct : P16618255465245785317.Spec := by
  intro n
  simp only [A029633, Nat.add_sub_cancel, A029633.P16618255465245785317.a, A029633.P3103712161572054441.a, A029615, A029615.P6413097162909646570.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A029649, A029649.P9567198299936449511.a, A029663, A029663.P14112828887232245740.a, A183569, A183569.P5499308566454369165.a, A014411, A014411.P10381451059067802495.f1, A014411.P10381451059067802495.f2, A014411.P10381451059067802495.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A008311, A008311.P16507071146551103518.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A206735, A206735.P15606171917528502899.a, A007318, A007318.P11755526479805562006.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A073424, A073424.P15285082429945185433.a, A082375, A082375.P11690082017939293058.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029633

/-! ## A029633.P3103712161572054441

`A029632(A183569(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A029633

/-- `A029632(A183569(n+1))` -/
def P3103712161572054441.Spec : Prop :=
  ∀ n, P3103712161572054441.a n = A029633 n

theorem P3103712161572054441.correct : P3103712161572054441.Spec := by
  intro n
  simp only [A029633]

end A029633

/-! ## A029633.P3158280659321989985

`A029618(lt[1, A026729(n)])`
-/

namespace A029633.P3158280659321989985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029633.P3158280659321989985

namespace A029633

/-- `A029618(lt[1, A026729(n)])` -/
def P3158280659321989985.Spec : Prop :=
  ∀ n, P3158280659321989985.a n = A029633 n

end A029633

/-! ## A029633.P7307737489596207245

`filter[A029632(n), A347523(#)]`
-/

namespace A029633.P7307737489596207245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A029633.P7307737489596207245

namespace A029633

/-- `filter[A029632(n), A347523(#)]` -/
def P7307737489596207245.Spec : Prop :=
  ∀ n, P7307737489596207245.a n = A029633 n

end A029633

/-!
# A029634: Odd numbers to right of central elements of the (3,2)-Pascal triangle A029618.

The programs for A029634, the canonical program `A029634.P17746885614992032582` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029634 has offset 0).

The definition of A029634 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1873 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029634.P17746885614992032582

`A029633(eq[1, A029633(n)%2])`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A029634

/-- `A029633(eq[1, A029633(n)%2])` -/
def P17746885614992032582.Spec : Prop :=
  ∀ n, P17746885614992032582.a n = A029634 n

theorem P17746885614992032582.correct : P17746885614992032582.Spec := by
  intro n
  simp only [A029634]

end A029634

/-! ## A029634.P3539838327444002623

`A029632(eq[1, A029632(n)%2])`
-/

namespace A029634.P3539838327444002623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029632 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029632 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029634.P3539838327444002623

namespace A029634

/-- `A029632(eq[1, A029632(n)%2])` -/
def P3539838327444002623.Spec : Prop :=
  ∀ n, P3539838327444002623.a n = A029634 n

end A029634

/-! ## A029634.P4741870354366789697

`A029618(eq[A061896(n)+1, A290452(n)])`
-/

namespace A029634.P4741870354366789697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061896 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029618 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029634.P4741870354366789697

namespace A029634

/-- `A029618(eq[A061896(n)+1, A290452(n)])` -/
def P4741870354366789697.Spec : Prop :=
  ∀ n, P4741870354366789697.a n = A029634 n

end A029634

/-! ## A029634.P4398053410179792900

`filter[A029632(n), A000035(#)]`
-/

namespace A029634.P4398053410179792900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029634.P4398053410179792900

namespace A029634

/-- `filter[A029632(n), A000035(#)]` -/
def P4398053410179792900.Spec : Prop :=
  ∀ n, P4398053410179792900.a n = A029634 n

end A029634

/-! ## A029634.P8458287862058089616

`filter[A029633(n), A000035(#)]`
-/

namespace A029634.P8458287862058089616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029634.P8458287862058089616

namespace A029634

/-- `filter[A029633(n), A000035(#)]` -/
def P8458287862058089616.Spec : Prop :=
  ∀ n, P8458287862058089616.a n = A029634 n

end A029634

/-!
# A029635: The (1,2)-Pascal triangle (or Lucas triangle) read by rows.

The programs for A029635, the canonical program `A029635.P8447122039939684101` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029635 has offset 0).

The definition of A029635 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029635.P8447122039939684101

`T(n-1,k-1)+T(n-1,k)` with `a(0)=2, a(1)=1`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029635

/-- `T(n-1,k-1)+T(n-1,k)` -/
def P8447122039939684101.Spec : Prop :=
  ∀ n, (P8447122039939684101.a n : ℤ) = A029635 n

theorem P8447122039939684101.correct : P8447122039939684101.Spec := by
  intro n
  simp only [A029635]

end A029635

/-! ## A029635.P2458038416063031528

`A061896(C(row(n)+col(n)+1, 2)+col(n))`
-/

namespace A029635.P2458038416063031528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061896 (Nat.choose (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 1) 2 + SequenceMachineLib.triCol n)

end

end A029635.P2458038416063031528

namespace A029635

/-- `A061896(C(row(n)+col(n)+1, 2)+col(n))` -/
def P2458038416063031528.Spec : Prop :=
  ∀ n, P2458038416063031528.a n = A029635 n

end A029635

/-! ## A029635.P7317980148876510381

`T(n-1,k)-floor(-T(n-1,k-1))` with `a(0)=2, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A029635.P7317980148876510381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n)

end

end A029635.P7317980148876510381

namespace A029635

/-- `T(n-1,k)-floor(-T(n-1,k-1))` -/
def P7317980148876510381.Spec : Prop :=
  ∀ n, P7317980148876510381.a n = A029635 n

end A029635

/-! ## A029635.P6501224060996424203

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` with `a(0)=2, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A029635.P6501224060996424203
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n

end

end A029635.P6501224060996424203

namespace A029635

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` -/
def P6501224060996424203.Spec : Prop :=
  ∀ n, (P6501224060996424203.a n : ℤ) = A029635 n

end A029635

/-! ## A029635.P8260786794267984814

`2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=2, a(1)=1`
-/

namespace A029635.P8260786794267984814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A029635.P8260786794267984814

namespace A029635

/-- `2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P8260786794267984814.Spec : Prop :=
  ∀ n, P8260786794267984814.a n = A029635 n

end A029635

/-! ## A029635.P14447282759070454877

`A097805(n)+A007318(n)`
-/

namespace A029635.P14447282759070454877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n + A007318 n

end

end A029635.P14447282759070454877

namespace A029635

/-- `A097805(n)+A007318(n)` -/
def P14447282759070454877.Spec : Prop :=
  ∀ n, P14447282759070454877.a n = A029635 n

end A029635

/-! ## A029635.P4019597335861418630

`A112467(n)+A029653(n)`
-/

namespace A029635.P4019597335861418630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112467 n + A029653 n

end

end A029635.P4019597335861418630

namespace A029635

/-- `A112467(n)+A029653(n)` -/
def P4019597335861418630.Spec : Prop :=
  ∀ n, P4019597335861418630.a n = A029635 n

end A029635

/-! ## A029635.P4297290008888065084

`A135226(n)+A023531(n)`
-/

namespace A029635.P4297290008888065084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 n + A023531 n

end

end A029635.P4297290008888065084

namespace A029635

/-- `A135226(n)+A023531(n)` -/
def P4297290008888065084.Spec : Prop :=
  ∀ n, P4297290008888065084.a n = A029635 n

end A029635

/-! ## A029635.P7163068862825929688

`A177767(n)+A132749(n)`
-/

namespace A029635.P7163068862825929688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177767 n + A132749 n

end

end A029635.P7163068862825929688

namespace A029635

/-- `A177767(n)+A132749(n)` -/
def P7163068862825929688.Spec : Prop :=
  ∀ n, P7163068862825929688.a n = A029635 n

end A029635

/-! ## A029635.P5880441743891545862

`A206735(n)+A135225(n)`
-/

namespace A029635.P5880441743891545862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n + A135225 n

end

end A029635.P5880441743891545862

namespace A029635

/-- `A206735(n)+A135225(n)` -/
def P5880441743891545862.Spec : Prop :=
  ∀ n, P5880441743891545862.a n = A029635 n

end A029635

/-! ## A029635.P4978422906779620157

`A095660(n)-A097805(n)`
-/

namespace A029635.P4978422906779620157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095660 n - A097805 n

end

end A029635.P4978422906779620157

namespace A029635

/-- `A095660(n)-A097805(n)` -/
def P4978422906779620157.Spec : Prop :=
  ∀ n, P4978422906779620157.a n = A029635 n

end A029635

/-! ## A029635.P15691476283834358885

`A014473(n)+A097805(n)+1`
-/

namespace A029635.P15691476283834358885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + (A097805 n + 1)

end

end A029635.P15691476283834358885

namespace A029635

/-- `A014473(n)+A097805(n)+1` -/
def P15691476283834358885.Spec : Prop :=
  ∀ n, P15691476283834358885.a n = A029635 n

end A029635

/-! ## A029635.P2087154483516007262

`A209561(n+1)+A156644(n)`
-/

namespace A029635.P2087154483516007262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209561 (n + 1) + A156644 n

end

end A029635.P2087154483516007262

namespace A029635

/-- `A209561(n+1)+A156644(n)` -/
def P2087154483516007262.Spec : Prop :=
  ∀ n, P2087154483516007262.a n = A029635 n

end A029635

/-! ## A029635.P10818121001889874034

`A028326(n)-A097805(n+1)`
-/

namespace A029635.P10818121001889874034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A097805 (n + 1)

end

end A029635.P10818121001889874034

namespace A029635

/-- `A028326(n)-A097805(n+1)` -/
def P10818121001889874034.Spec : Prop :=
  ∀ n, P10818121001889874034.a n = A029635 n

end A029635

/-! ## A029635.P15860148661173909713

`(A095660(n)+A007318(n))/2`
-/

namespace A029635.P15860148661173909713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A095660 n + A007318 n : ℚ) / 2

end

end A029635.P15860148661173909713

namespace A029635

/-- `(A095660(n)+A007318(n))/2` -/
def P15860148661173909713.Spec : Prop :=
  ∀ n, P15860148661173909713.a n = (A029635 n : ℚ)

end A029635

/-! ## A029635.P9999352052773860407

`A097805(n)+A028326(n)/2`
-/

namespace A029635.P9999352052773860407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097805 n : ℚ) + (A028326 n : ℚ) / 2

end

end A029635.P9999352052773860407

namespace A029635

/-- `A097805(n)+A028326(n)/2` -/
def P9999352052773860407.Spec : Prop :=
  ∀ n, P9999352052773860407.a n = (A029635 n : ℚ)

end A029635

/-! ## A029635.P2744592780508017266

`2*A095660(n)-A095666(n)`
-/

namespace A029635.P2744592780508017266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A095660 n - A095666 n

end

end A029635.P2744592780508017266

namespace A029635

/-- `2*A095660(n)-A095666(n)` -/
def P2744592780508017266.Spec : Prop :=
  ∀ n, P2744592780508017266.a n = A029635 n

end A029635

/-! ## A029635.P8127564379439250188

`2*A095666(n)-A096956(n)`
-/

namespace A029635.P8127564379439250188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A095666 n - A096956 n

end

end A029635.P8127564379439250188

namespace A029635

/-- `2*A095666(n)-A096956(n)` -/
def P8127564379439250188.Spec : Prop :=
  ∀ n, P8127564379439250188.a n = A029635 n

end A029635

/-! ## A029635.P17165069565986362331

`A095666(n)-2*A097805(n)`
-/

namespace A029635.P17165069565986362331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095666 n - 2 * A097805 n

end

end A029635.P17165069565986362331

namespace A029635

/-- `A095666(n)-2*A097805(n)` -/
def P17165069565986362331.Spec : Prop :=
  ∀ n, P17165069565986362331.a n = A029635 n

end A029635

/-! ## A029635.P8411965614802228480

`lcm(A054977(n), A293600(n+1))`
-/

namespace A029635.P8411965614802228480
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A054977 n) (A293600 (n + 1))

end

end A029635.P8411965614802228480

namespace A029635

/-- `lcm(A054977(n), A293600(n+1))` -/
def P8411965614802228480.Spec : Prop :=
  ∀ n, (P8411965614802228480.a n : ℤ) = A029635 n

end A029635

/-!
# A029638: Numbers in the (1,2)-Pascal triangle A029635 that are different from 1.

The programs for A029638, the canonical program `A029638.P12633178312082655939` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029638 has offset 1).

The definition of A029638 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029638.P3722408032746023456

`A097207(n)+char[∑[n]]`
-/

namespace A029638.P3722408032746023456
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A029638.P3722408032746023456

namespace A029638

/-- `A097207(n)+char[∑[n]]` -/
def P3722408032746023456.Spec : Prop :=
  ∀ n, P3722408032746023456.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P15471501567990801004

`A029637(1+n)+char[∑[n]]`
-/

namespace A029638.P15471501567990801004
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029637 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A029638.P15471501567990801004

namespace A029638

/-- `A029637(1+n)+char[∑[n]]` -/
def P15471501567990801004.Spec : Prop :=
  ∀ n, P15471501567990801004.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P94290096219905887

`A029656(row(n)*(row(n)+3)/2-col(n)+2)`
-/

namespace A029638.P94290096219905887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + 2)).toNat

end

end A029638.P94290096219905887

namespace A029638

/-- `A029656(row(n)*(row(n)+3)/2-col(n)+2)` -/
def P94290096219905887.Spec : Prop :=
  ∀ n, P94290096219905887.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P4717387112989930660

`A029637(n+1)*A035214(n)`
-/

namespace A029638.P4717387112989930660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029637 (n + 1) * A035214 n

end

end A029638.P4717387112989930660

namespace A029638

/-- `A029637(n+1)*A035214(n)` -/
def P4717387112989930660.Spec : Prop :=
  ∀ n, P4717387112989930660.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P12633178312082655939

`A074909(n)+A007318(abs(1-n))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029638

/-- `A074909(n)+A007318(abs(1-n))` -/
def P12633178312082655939.Spec : Prop :=
  ∀ n, P12633178312082655939.a n = A029638 (n + 1)

theorem P12633178312082655939.correct : P12633178312082655939.Spec := by
  intro n
  simp only [A029638, Nat.add_sub_cancel]

end A029638

/-! ## A029638.P7864195469484757886

`(A010054(n)+1)*A029637(n+1)`
-/

namespace A029638.P7864195469484757886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010054 n + 1) * A029637 (n + 1)

end

end A029638.P7864195469484757886

namespace A029638

/-- `(A010054(n)+1)*A029637(n+1)` -/
def P7864195469484757886.Spec : Prop :=
  ∀ n, P7864195469484757886.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P4479785149242619601

`A007318(abs(1-n))+A007318(A007401(n+1))`
-/

namespace A029638.P4479785149242619601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 |1 - (n : ℤ)|.toNat + A007318 (A007401 (n + 1)).toNat

end

end A029638.P4479785149242619601

namespace A029638

/-- `A007318(abs(1-n))+A007318(A007401(n+1))` -/
def P4479785149242619601.Spec : Prop :=
  ∀ n, P4479785149242619601.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P15178754721461424672

`A029635(comp[∑[1+n]])`
-/

namespace A029638.P15178754721461424672
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A029638.P15178754721461424672

namespace A029638

/-- `A029635(comp[∑[1+n]])` -/
def P15178754721461424672.Spec : Prop :=
  ∀ n, P15178754721461424672.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P17009206281079599480

`A135225(C(row(n)+2, 2)+col(n))+A007318(C(row(n)+2, 2)+col(n))`
-/

namespace A029638.P17009206281079599480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135225 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + SequenceMachineLib.triCol n) + A007318 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + SequenceMachineLib.triCol n)

end

end A029638.P17009206281079599480

namespace A029638

/-- `A135225(C(row(n)+2, 2)+col(n))+A007318(C(row(n)+2, 2)+col(n))` -/
def P17009206281079599480.Spec : Prop :=
  ∀ n, P17009206281079599480.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P942115422881038969

`2*A074909(n)-A318518(A124927(n))`
-/

namespace A029638.P942115422881038969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074909 n - A318518 (A124927 n).toNat

end

end A029638.P942115422881038969

namespace A029638

/-- `2*A074909(n)-A318518(A124927(n))` -/
def P942115422881038969.Spec : Prop :=
  ∀ n, P942115422881038969.a n = A029638 (n + 1)

end A029638

/-! ## A029638.P14963574648512535616

`A181440(A029637(n+1))`
-/

namespace A029638.P14963574648512535616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A029637 (n + 1)).toNat

end

end A029638.P14963574648512535616

namespace A029638

/-- `A181440(A029637(n+1))` -/
def P14963574648512535616.Spec : Prop :=
  ∀ n, P14963574648512535616.a n = A029638 (n + 1)

end A029638

/-!
# A029639: Odd numbers in the (1,2)-Pascal triangle A029635 that are different from 1.

The programs for A029639, the canonical program `A029639.P11895720581675833266` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029639 has offset 0).

The definition of A029639 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9473 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029639.P11895720581675833266

`A029652(lt[1, A029652(1+n)]+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029639

/-- `A029652(lt[1, A029652(1+n)]+1)` -/
def P11895720581675833266.Spec : Prop :=
  ∀ n, P11895720581675833266.a n = A029639 n

theorem P11895720581675833266.correct : P11895720581675833266.Spec := by
  intro n
  simp only [A029639]

end A029639

/-! ## A029639.P7560014210709650529

`A029652(lt[3, A029622(n)])`
-/

namespace A029639.P7560014210709650529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029622 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029652 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029639.P7560014210709650529

namespace A029639

/-- `A029652(lt[3, A029622(n)])` -/
def P7560014210709650529.Spec : Prop :=
  ∀ n, P7560014210709650529.a n = A029639 n

end A029639

/-! ## A029639.P18157386468425786694

`A097207(eq[A004198(n), A010054(n)])`
-/

namespace A029639.P18157386468425786694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004198 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029639.P18157386468425786694

namespace A029639

/-- `A097207(eq[A004198(n), A010054(n)])` -/
def P18157386468425786694.Spec : Prop :=
  ∀ n, P18157386468425786694.a n = A029639 n

end A029639

/-! ## A029639.P12698624116787222436

`A029635(eq[A167407(n), A290452(n)])`
-/

namespace A029639.P12698624116787222436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167407 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029639.P12698624116787222436

namespace A029639

/-- `A029635(eq[A167407(n), A290452(n)])` -/
def P12698624116787222436.Spec : Prop :=
  ∀ n, P12698624116787222436.a n = A029639 n

end A029639

/-! ## A029639.P7097123603192252062

`filter[A029652(n+1), A347523(#)]`
-/

namespace A029639.P7097123603192252062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029652 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A029639.P7097123603192252062

namespace A029639

/-- `filter[A029652(n+1), A347523(#)]` -/
def P7097123603192252062.Spec : Prop :=
  ∀ n, P7097123603192252062.a n = A029639 n

end A029639

/-! ## A029639.P11214043595230980556

`filter[A029635(n), A266070(#)]`
-/

namespace A029639.P11214043595230980556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029639.P11214043595230980556

namespace A029639

/-- `filter[A029635(n), A266070(#)]` -/
def P11214043595230980556.Spec : Prop :=
  ∀ n, P11214043595230980556.a n = A029639 n

end A029639

/-! ## A029639.P16192107658971977593

`filter[A135226(n), A266070(#)]`
-/

namespace A029639.P16192107658971977593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029639.P16192107658971977593

namespace A029639

/-- `filter[A135226(n), A266070(#)]` -/
def P16192107658971977593.Spec : Prop :=
  ∀ n, P16192107658971977593.a n = A029639 n

end A029639

/-! ## A029639.P15901631107402731976

`filter[A135226(n), A266719(#)]`
-/

namespace A029639.P15901631107402731976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A029639.P15901631107402731976

namespace A029639

/-- `filter[A135226(n), A266719(#)]` -/
def P15901631107402731976.Spec : Prop :=
  ∀ n, P15901631107402731976.a n = A029639 n

end A029639

/-! ## A029639.P16710935717862224893

`filter[A135226(n), A296066(#)]`
-/

namespace A029639.P16710935717862224893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A029639.P16710935717862224893

namespace A029639

/-- `filter[A135226(n), A296066(#)]` -/
def P16710935717862224893.Spec : Prop :=
  ∀ n, P16710935717862224893.a n = A029639 n

end A029639

/-! ## A029639.P9685188713016509041

`filter[A029638(n+1), A000035(#)]`
-/

namespace A029639.P9685188713016509041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029638 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029639.P9685188713016509041

namespace A029639

/-- `filter[A029638(n+1), A000035(#)]` -/
def P9685188713016509041.Spec : Prop :=
  ∀ n, P9685188713016509041.a n = A029639 n

end A029639

/-!
# A029640: Even numbers in the (1,2)-Pascal triangle A029635.

The programs for A029640, the canonical program `A029640.P8656181183472079223` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029640 has offset 1).

The definition of A029640 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7729 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029640.P795576023487328419

`2*A051467(abs(1-n))`
-/

namespace A029640.P795576023487328419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051467 |1 - (n : ℤ)|.toNat

end

end A029640.P795576023487328419

namespace A029640

/-- `2*A051467(abs(1-n))` -/
def P795576023487328419.Spec : Prop :=
  ∀ n, P795576023487328419.a n = A029640 (n + 1)

end A029640

/-! ## A029640.P8656181183472079223

`A029635(eq[0, A029635(n)%2])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029640

/-- `A029635(eq[0, A029635(n)%2])` -/
def P8656181183472079223.Spec : Prop :=
  ∀ n, P8656181183472079223.a n = A029640 (n + 1)

theorem P8656181183472079223.correct : P8656181183472079223.Spec := by
  intro n
  simp only [A029640, Nat.add_sub_cancel]

end A029640

/-! ## A029640.P17965549201704953946

`filter[A029635(n), A059841(#)]`
-/

namespace A029640.P17965549201704953946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029640.P17965549201704953946

namespace A029640

/-- `filter[A029635(n), A059841(#)]` -/
def P17965549201704953946.Spec : Prop :=
  ∀ n, P17965549201704953946.a n = A029640 (n + 1)

end A029640

/-! ## A029640.P13013170126996709134

`filter[A029638(n+1), A059841(#)]`
-/

namespace A029640.P13013170126996709134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029638 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029640.P13013170126996709134

namespace A029640

/-- `filter[A029638(n+1), A059841(#)]` -/
def P13013170126996709134.Spec : Prop :=
  ∀ n, P13013170126996709134.a n = A029640 (n + 1)

end A029640

/-! ## A029640.P2174331809850996393

`filter[A029638(n+1), A135528(#)]`
-/

namespace A029640.P2174331809850996393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029638 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A029640.P2174331809850996393

namespace A029640

/-- `filter[A029638(n+1), A135528(#)]` -/
def P2174331809850996393.Spec : Prop :=
  ∀ n, P2174331809850996393.a n = A029640 (n + 1)

end A029640

/-! ## A029640.P2621097719148028367

`filter[A029638(n+1), A266591(#)]`
-/

namespace A029640.P2621097719148028367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029638 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A029640.P2621097719148028367

namespace A029640

/-- `filter[A029638(n+1), A266591(#)]` -/
def P2621097719148028367.Spec : Prop :=
  ∀ n, P2621097719148028367.a n = A029640 (n + 1)

end A029640

/-!
# A029641: Even numbers in the (1,2)-Pascal triangle A029635 that are different from 2.

The programs for A029641, the canonical program `A029641.P5309606783761197821` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029641 has offset 0).

The definition of A029641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7718 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029641.P16517855612956129923

`2*A051468(n)`
-/

namespace A029641.P16517855612956129923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051468 n

end

end A029641.P16517855612956129923

namespace A029641

/-- `2*A051468(n)` -/
def P16517855612956129923.Spec : Prop :=
  ∀ n, P16517855612956129923.a n = A029641 n

end A029641

/-! ## A029641.P12720113290851660163

`2*(A051456(n)-sqrt(A014727(n)))`
-/

namespace A029641.P12720113290851660163
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((A051456 n : ℝ) - Real.sqrt (A014727 n : ℝ))

end

end A029641.P12720113290851660163

namespace A029641

/-- `2*(A051456(n)-sqrt(A014727(n)))` -/
def P12720113290851660163.Spec : Prop :=
  ∀ n, P12720113290851660163.a n = (A029641 n : ℝ)

end A029641

/-! ## A029641.P12257753816725292849

`2*(A051456(n)-A014428(n+1))`
-/

namespace A029641.P12257753816725292849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051456 n - A014428 (n + 1))

end

end A029641.P12257753816725292849

namespace A029641

/-- `2*(A051456(n)-A014428(n+1))` -/
def P12257753816725292849.Spec : Prop :=
  ∀ n, P12257753816725292849.a n = A029641 n

end A029641

/-! ## A029641.P2851807421510466101

`A051468(n)+A051468(n)%A051456(n)`
-/

namespace A029641.P2851807421510466101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051468 n + Int.tmod (A051468 n) (A051456 n)

end

end A029641.P2851807421510466101

namespace A029641

/-- `A051468(n)+A051468(n)%A051456(n)` -/
def P2851807421510466101.Spec : Prop :=
  ∀ n, P2851807421510466101.a n = A029641 n

end A029641

/-! ## A029641.P17022318198960243212

`2*A051467(lt[1, A051455(n)])`
-/

namespace A029641.P17022318198960243212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051467 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029641.P17022318198960243212

namespace A029641

/-- `2*A051467(lt[1, A051455(n)])` -/
def P17022318198960243212.Spec : Prop :=
  ∀ n, P17022318198960243212.a n = A029641 n

end A029641

/-! ## A029641.P2084206048969114388

`2*A051467(lt[1, A051467(n)])`
-/

namespace A029641.P2084206048969114388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051467 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051467 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029641.P2084206048969114388

namespace A029641

/-- `2*A051467(lt[1, A051467(n)])` -/
def P2084206048969114388.Spec : Prop :=
  ∀ n, P2084206048969114388.a n = A029641 n

end A029641

/-! ## A029641.P9908485511867330062

`A097207(A268232(n+1))`
-/

namespace A029641.P9908485511867330062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (A268232 (n + 1)).toNat

end

end A029641.P9908485511867330062

namespace A029641

/-- `A097207(A268232(n+1))` -/
def P9908485511867330062.Spec : Prop :=
  ∀ n, P9908485511867330062.a n = A029641 n

end A029641

/-! ## A029641.P12315443727685227867

`A029637(A268232(n+1)+1)`
-/

namespace A029641.P12315443727685227867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029637 (A268232 (n + 1) + 1).toNat

end

end A029641.P12315443727685227867

namespace A029641

/-- `A029637(A268232(n+1)+1)` -/
def P12315443727685227867.Spec : Prop :=
  ∀ n, P12315443727685227867.a n = A029641 n

end A029641

/-! ## A029641.P5309606783761197821

`A029638(A268232(n+1)+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029641

/-- `A029638(A268232(n+1)+1)` -/
def P5309606783761197821.Spec : Prop :=
  ∀ n, P5309606783761197821.a n = A029641 n

theorem P5309606783761197821.correct : P5309606783761197821.Spec := by
  intro n
  simp only [A029641]

end A029641

/-! ## A029641.P1761303558268930547

`2*(A051597(A268232(n+1))-A051429(n))`
-/

namespace A029641.P1761303558268930547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051597 (A268232 (n + 1)).toNat - A051429 n)

end

end A029641.P1761303558268930547

namespace A029641

/-- `2*(A051597(A268232(n+1))-A051429(n))` -/
def P1761303558268930547.Spec : Prop :=
  ∀ n, P1761303558268930547.a n = A029641 n

end A029641

/-!
# A029642: Distinct odd numbers in the (1,2)-Pascal triangle A029635.

The programs for A029642, there is no canonical definition to state claims against.
-/

/-! ## A029642.P17086082306805986587

`filter[A029636(n+1), A000035(#)]`
-/

namespace A029642.P17086082306805986587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029636 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029642.P17086082306805986587

/-!
# A029643: Even numbers to the right of the central numbers of the (1,2)-Pascal triangle A029635.

The programs for A029643, there is no canonical definition to state claims against.
-/

/-! ## A029643.P17937609221023929785

`2*A051469(n)`
-/

namespace A029643.P17937609221023929785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051469 n

end

end A029643.P17937609221023929785

/-! ## A029643.P14847174939394014219

`A051469(char[1]+n)+A051469(n)`
-/

namespace A029643.P14847174939394014219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051469 ((if ∃ j, f1 j = n then 1 else 0) + n) + A051469 n

end

end A029643.P14847174939394014219

/-! ## A029643.P7367652267895311215

`A051469(A233583(n+1))/(1-1/2)`
-/

namespace A029643.P7367652267895311215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051469 (A233583 (n + 1)).toNat : ℚ) / (1 - (1 : ℚ) / 2)

end

end A029643.P7367652267895311215

/-! ## A029643.P2218390827642563041

`A051469(n)+A051469(n)%A051475(n)`
-/

namespace A029643.P2218390827642563041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051469 n + Int.tmod (A051469 n) (A051475 n)

end

end A029643.P2218390827642563041

/-! ## A029643.P2356725810129079296

`A004277(A051469(n))`
-/

namespace A029643.P2356725810129079296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A051469 n).toNat

end

end A029643.P2356725810129079296

/-!
# A029644: Numbers to the left of the central numbers of the (1,2)-Pascal triangle A029635.

The programs for A029644, the canonical program `A029644.P14451125049666601969` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029644 has offset 0).

The definition of A029644 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029644.P8525318335475098431

`A029662(n)-A008315(n)`
-/

namespace A029644.P8525318335475098431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029662 n - A008315 n

end

end A029644.P8525318335475098431

namespace A029644

/-- `A029662(n)-A008315(n)` -/
def P8525318335475098431.Spec : Prop :=
  ∀ n, P8525318335475098431.a n = A029644 n

/-- Found by the tactic `unfold_references`. -/
theorem P8525318335475098431.correct : P8525318335475098431.Spec := by
  intro n
  simp only [A029644, Nat.add_sub_cancel, A029644.P8525318335475098431.a, A029644.P14451125049666601969.a, A008315, A008315.P15103667333557069867.a, A014462, A014462.P14691259310245244798.a, A029662, A029662.P6655327354340354651.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029644

/-! ## A029644.P16085832370402861661

`A029610(n)-A014462(n+1)`
-/

namespace A029644.P16085832370402861661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029610 n - A014462 (n + 1)

end

end A029644.P16085832370402861661

namespace A029644

/-- `A029610(n)-A014462(n+1)` -/
def P16085832370402861661.Spec : Prop :=
  ∀ n, P16085832370402861661.a n = A029644 n

/-- Found by the tactic `unfold_references`. -/
theorem P16085832370402861661.correct : P16085832370402861661.Spec := by
  intro n
  simp only [A029644, Nat.add_sub_cancel, A029644.P16085832370402861661.a, A029644.P14451125049666601969.a, A014462, A014462.P14691259310245244798.a, A029610, A029610.P915263053335155690.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A008315, A008315.P15103667333557069867.a, A029628, A029628.P6623095559692305680.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029644

/-! ## A029644.P14451125049666601969

`2*A014462(n+1)-A034868(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029644

/-- `2*A014462(n+1)-A034868(n)` -/
def P14451125049666601969.Spec : Prop :=
  ∀ n, P14451125049666601969.a n = A029644 n

theorem P14451125049666601969.correct : P14451125049666601969.Spec := by
  intro n
  simp only [A029644]

end A029644

/-! ## A029644.P13014883926103532429

`A029635(eq[0, A026729(n)])`
-/

namespace A029644.P13014883926103532429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029644.P13014883926103532429

namespace A029644

/-- `A029635(eq[0, A026729(n)])` -/
def P13014883926103532429.Spec : Prop :=
  ∀ n, P13014883926103532429.a n = A029644 n

end A029644

/-! ## A029644.P1536485051756096480

`A135226(eq[A100218(n)², A100218(n)])`
-/

namespace A029644.P1536485051756096480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029644.P1536485051756096480

namespace A029644

/-- `A135226(eq[A100218(n)², A100218(n)])` -/
def P1536485051756096480.Spec : Prop :=
  ∀ n, P1536485051756096480.a n = A029644 n

end A029644

/-! ## A029644.P23825501929191491

`A029637(A274427(n+1))`
-/

namespace A029644.P23825501929191491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029637 (A274427 (n + 1)).toNat

end

end A029644.P23825501929191491

namespace A029644

/-- `A029637(A274427(n+1))` -/
def P23825501929191491.Spec : Prop :=
  ∀ n, P23825501929191491.a n = A029644 n

end A029644

/-!
# A029645: Numbers to the left of the central elements of the (1,2)-Pascal triangle A029635 that are different from 1.

The programs for A029645, the canonical program `A029645.P11204956944610452439` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029645 has offset 0).

The definition of A029645 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029645.P11204956944610452439

`A029611(n)-A014463(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A029645

/-- `A029611(n)-A014463(n+1)` -/
def P11204956944610452439.Spec : Prop :=
  ∀ n, P11204956944610452439.a n = A029645 n

theorem P11204956944610452439.correct : P11204956944610452439.Spec := by
  intro n
  simp only [A029645]

end A029645

/-! ## A029645.P3208026862573222260

`A014463(n+1)+A014462(A000037(n+1))`
-/

namespace A029645.P3208026862573222260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014463 (n + 1) + A014462 (A000037 (n + 1)).toNat

end

end A029645.P3208026862573222260

namespace A029645

/-- `A014463(n+1)+A014462(A000037(n+1))` -/
def P3208026862573222260.Spec : Prop :=
  ∀ n, P3208026862573222260.a n = A029645 n

/-- Found by the tactic `unfold_references`. -/
theorem P3208026862573222260.correct : P3208026862573222260.Spec := by
  intro n
  simp only [A029645, Nat.add_sub_cancel, A029645.P3208026862573222260.a, A029645.P11204956944610452439.a, A000037, A000037.P3199287792184117507.a, A014462, A014462.P14691259310245244798.a, A014463, A014463.P16967897045246173623.a, A029611, A029611.P3448334878151110243.a, A000267, A000267.P8737011026442136894.a, A055087, A055087.P7292023998189211287.a, A080037, A080037.P7803047585790766488.a, A049068, A049068.P6609318107156725997.a, A240025, A240025.P6086676864116806394.a, A000007, A000007.P6599383543502402472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029645

/-! ## A029645.P4824901416554181468

`A029644(A049068(1+n))`
-/

namespace A029645.P4824901416554181468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029644 (A049068 (1 + n)).toNat

end

end A029645.P4824901416554181468

namespace A029645

/-- `A029644(A049068(1+n))` -/
def P4824901416554181468.Spec : Prop :=
  ∀ n, P4824901416554181468.a n = A029645 n

end A029645

/-! ## A029645.P1126727283145554313

`A097207(eq[1, A080343(n)])`
-/

namespace A029645.P1126727283145554313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080343 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029645.P1126727283145554313

namespace A029645

/-- `A097207(eq[1, A080343(n)])` -/
def P1126727283145554313.Spec : Prop :=
  ∀ n, P1126727283145554313.a n = A029645 n

end A029645

/-! ## A029645.P13021583459948963232

`A029635(eq[0, A100218(n)])`
-/

namespace A029645.P13021583459948963232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029645.P13021583459948963232

namespace A029645

/-- `A029635(eq[0, A100218(n)])` -/
def P13021583459948963232.Spec : Prop :=
  ∀ n, P13021583459948963232.a n = A029645 n

end A029645

/-! ## A029645.P5012197449690544267

`A135226(eq[0, A100218(n)])`
-/

namespace A029645.P5012197449690544267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029645.P5012197449690544267

namespace A029645

/-- `A135226(eq[0, A100218(n)])` -/
def P5012197449690544267.Spec : Prop :=
  ∀ n, P5012197449690544267.a n = A029645 n

end A029645

/-! ## A029645.P3209411255252163107

`A115241(lt[1, A077029(n+1)])`
-/

namespace A029645.P3209411255252163107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077029 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115241 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029645.P3209411255252163107

namespace A029645

/-- `A115241(lt[1, A077029(n+1)])` -/
def P3209411255252163107.Spec : Prop :=
  ∀ n, P3209411255252163107.a n = A029645 n

end A029645

/-!
# A029646: Odd numbers to the left of the central elements of the (1,2)-Pascal triangle A029635.

The programs for A029646, the canonical program `A029646.P63597527185748147` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029646 has offset 0).

The definition of A029646 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1861 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029646.P63597527185748147

`A029644(eq[1, A130047(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029646

/-- `A029644(eq[1, A130047(n)])` -/
def P63597527185748147.Spec : Prop :=
  ∀ n, P63597527185748147.a n = A029646 n

theorem P63597527185748147.correct : P63597527185748147.Spec := by
  intro n
  simp only [A029646]

end A029646

/-! ## A029646.P1270927750443486506

`A097207(eq[A010783(n+1), A047999(n)])`
-/

namespace A029646.P1270927750443486506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029646.P1270927750443486506

namespace A029646

/-- `A097207(eq[A010783(n+1), A047999(n)])` -/
def P1270927750443486506.Spec : Prop :=
  ∀ n, P1270927750443486506.a n = A029646 n

end A029646

/-! ## A029646.P6482745492514263428

`A029635(lt[A107131(n), A008949(n)%2])`
-/

namespace A029646.P6482745492514263428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107131 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008949 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029646.P6482745492514263428

namespace A029646

/-- `A029635(lt[A107131(n), A008949(n)%2])` -/
def P6482745492514263428.Spec : Prop :=
  ∀ n, P6482745492514263428.a n = A029646 n

end A029646

/-! ## A029646.P17183553021594125975

`filter[A029644(n), A374134(#)]`
-/

namespace A029646.P17183553021594125975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029644 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A029646.P17183553021594125975

namespace A029646

/-- `filter[A029644(n), A374134(#)]` -/
def P17183553021594125975.Spec : Prop :=
  ∀ n, P17183553021594125975.a n = A029646 n

end A029646

/-! ## A029646.P8673907213351712394

`filter[A029644(n), A000035(#)]`
-/

namespace A029646.P8673907213351712394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029644 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029646.P8673907213351712394

namespace A029646

/-- `filter[A029644(n), A000035(#)]` -/
def P8673907213351712394.Spec : Prop :=
  ∀ n, P8673907213351712394.a n = A029646 n

end A029646

/-!
# A029647: Even numbers to the left of the central elements of the (1,2)-Pascal triangle A029635.

The programs for A029647, the canonical program `A029647.P16607861063663059710` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029647 has offset 0).

The definition of A029647 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8139 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029647.P17163703882034329028

`2*A051471(n)`
-/

namespace A029647.P17163703882034329028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051471 n

end

end A029647.P17163703882034329028

namespace A029647

/-- `2*A051471(n)` -/
def P17163703882034329028.Spec : Prop :=
  ∀ n, P17163703882034329028.a n = A029647 n

end A029647

/-! ## A029647.P17572553588867642456

`A051471(sqrt(A000290(n)))/(1-1/2)`
-/

namespace A029647.P17572553588867642456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051471 (SequenceMachineLib.roundAway (Real.sqrt (A000290 n : ℝ))).toNat : ℚ) / (1 - (1 : ℚ) / 2)

end

end A029647.P17572553588867642456

namespace A029647

/-- `A051471(sqrt(A000290(n)))/(1-1/2)` -/
def P17572553588867642456.Spec : Prop :=
  ∀ n, P17572553588867642456.a n = (A029647 n : ℚ)

end A029647

/-! ## A029647.P1599037185257110598

`A051471(sqrt(A000290(n)))+A051471(n)`
-/

namespace A029647.P1599037185257110598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051471 (SequenceMachineLib.roundAway (Real.sqrt (A000290 n : ℝ))).toNat + A051471 n

end

end A029647.P1599037185257110598

namespace A029647

/-- `A051471(sqrt(A000290(n)))+A051471(n)` -/
def P1599037185257110598.Spec : Prop :=
  ∀ n, P1599037185257110598.a n = A029647 n

end A029647

/-! ## A029647.P4711736690163392924

`A051471(A005843(n)/2)+A051471(n)`
-/

namespace A029647.P4711736690163392924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051471 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A051471 n

end

end A029647.P4711736690163392924

namespace A029647

/-- `A051471(A005843(n)/2)+A051471(n)` -/
def P4711736690163392924.Spec : Prop :=
  ∀ n, P4711736690163392924.a n = A029647 n

end A029647

/-! ## A029647.P8466938205593468351

`A051471(A005843(n)-n)+A051471(n)`
-/

namespace A029647.P8466938205593468351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051471 (A005843 n - (n : ℤ)).toNat + A051471 n

end

end A029647.P8466938205593468351

namespace A029647

/-- `A051471(A005843(n)-n)+A051471(n)` -/
def P8466938205593468351.Spec : Prop :=
  ∀ n, P8466938205593468351.a n = A029647 n

end A029647

/-! ## A029647.P16607861063663059710

`A029644(eq[0, A130047(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029647

/-- `A029644(eq[0, A130047(n)])` -/
def P16607861063663059710.Spec : Prop :=
  ∀ n, P16607861063663059710.a n = A029647 n

theorem P16607861063663059710.correct : P16607861063663059710.Spec := by
  intro n
  simp only [A029647]

end A029647

/-! ## A029647.P7459360195515872493

`A051471(A004526(n+1+n))+A051471(n)`
-/

namespace A029647.P7459360195515872493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051471 (A004526 (n + 1 + n)).toNat + A051471 n

end

end A029647.P7459360195515872493

namespace A029647

/-- `A051471(A004526(n+1+n))+A051471(n)` -/
def P7459360195515872493.Spec : Prop :=
  ∀ n, P7459360195515872493.a n = A029647 n

end A029647

/-! ## A029647.P8458012904012667195

`2*A051467(lt[A051433(n), A051455(n)])`
-/

namespace A029647.P8458012904012667195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051433 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051455 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051467 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029647.P8458012904012667195

namespace A029647

/-- `2*A051467(lt[A051433(n), A051455(n)])` -/
def P8458012904012667195.Spec : Prop :=
  ∀ n, P8458012904012667195.a n = A029647 n

end A029647

/-!
# A029648: Numbers to the right of the central elements of the (1,2)-Pascal triangle A029635.

The programs for A029648, the canonical program `A029648.P5252646046348079995` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029648 has offset 0).

The definition of A029648 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029648.P5252646046348079995

`A029666(n)+A008313(n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A029648

/-- `A029666(n)+A008313(n)` -/
def P5252646046348079995.Spec : Prop :=
  ∀ n, P5252646046348079995.a n = A029648 n

theorem P5252646046348079995.correct : P5252646046348079995.Spec := by
  intro n
  simp only [A029648]

end A029648

/-! ## A029648.P13994591014845159247

`A034869(n)+A014413(n+1)`
-/

namespace A029648.P13994591014845159247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034869 n + A014413 (n + 1)

end

end A029648.P13994591014845159247

namespace A029648

/-- `A034869(n)+A014413(n+1)` -/
def P13994591014845159247.Spec : Prop :=
  ∀ n, P13994591014845159247.a n = A029648 n

end A029648

/-! ## A029648.P15636033335503110241

`A029614(n)-A014413(n+1)`
-/

namespace A029648.P15636033335503110241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n - A014413 (n + 1)

end

end A029648.P15636033335503110241

namespace A029648

/-- `A029614(n)-A014413(n+1)` -/
def P15636033335503110241.Spec : Prop :=
  ∀ n, P15636033335503110241.a n = A029648 n

/-- Found by the tactic `unfold_references`. -/
theorem P15636033335503110241.correct : P15636033335503110241.Spec := by
  intro n
  simp only [A029648, Nat.add_sub_cancel, A029648.P15636033335503110241.a, A029648.P5252646046348079995.a, A008313, A008313.P7466062722273303324.a, A014413, A014413.P15091523655481802005.a, A029614, A029614.P3750468161563103685.a, A029666, A029666.P12567084913895410295.a, A008311, A008311.P16507071146551103518.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A000267, A000267.P8737011026442136894.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A082375, A082375.P11690082017939293058.a, A161680, A161680.P17206074215489759881.a, A322832, A322832.P4257575422464920388.a, A000034, A000034.P10773112074177680709.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A206735, A206735.P15606171917528502899.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029648

/-! ## A029648.P12001803073764806323

`A034869(n)+A028330(n)/2`
-/

namespace A029648.P12001803073764806323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034869 n : ℚ) + (A028330 n : ℚ) / 2

end

end A029648.P12001803073764806323

namespace A029648

/-- `A034869(n)+A028330(n)/2` -/
def P12001803073764806323.Spec : Prop :=
  ∀ n, P12001803073764806323.a n = (A029648 n : ℚ)

end A029648

/-! ## A029648.P8567513765669690397

`(A034869(n)+A029614(n))/2`
-/

namespace A029648.P8567513765669690397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034869 n + A029614 n : ℚ) / 2

end

end A029648.P8567513765669690397

namespace A029648

/-- `(A034869(n)+A029614(n))/2` -/
def P8567513765669690397.Spec : Prop :=
  ∀ n, P8567513765669690397.a n = (A029648 n : ℚ)

end A029648

/-! ## A029648.P17564170466616110542

`A029614(n)-A028330(n)/2`
-/

namespace A029648.P17564170466616110542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029614 n : ℚ) - (A028330 n : ℚ) / 2

end

end A029648.P17564170466616110542

namespace A029648

/-- `A029614(n)-A028330(n)/2` -/
def P17564170466616110542.Spec : Prop :=
  ∀ n, P17564170466616110542.a n = (A029648 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17564170466616110542.correct : P17564170466616110542.Spec := by
  intro n
  simp only [A029648, Nat.add_sub_cancel, A029648.P17564170466616110542.a, A029648.P5252646046348079995.a, A008313, A008313.P7466062722273303324.a, A028330, A028330.P6625420377303343371.a, A029614, A029614.P3750468161563103685.a, A029666, A029666.P12567084913895410295.a, A008311, A008311.P16507071146551103518.a, A014413, A014413.P15091523655481802005.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A082375, A082375.P11690082017939293058.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A000034, A000034.P10773112074177680709.a, A000267, A000267.P8737011026442136894.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A122197, A122197.P4223396972267691169.a, A161680, A161680.P17206074215489759881.a, A199474, A199474.P17289938978720021697.a, A206735, A206735.P15606171917528502899.a, A322832, A322832.P4257575422464920388.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029648

/-! ## A029648.P7233195282817512486

`A014413(n+1)+A111417(n)+A008311(n)`
-/

namespace A029648.P7233195282817512486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014413 (n + 1) + (A111417 n + A008311 n)

end

end A029648.P7233195282817512486

namespace A029648

/-- `A014413(n+1)+A111417(n)+A008311(n)` -/
def P7233195282817512486.Spec : Prop :=
  ∀ n, P7233195282817512486.a n = A029648 n

end A029648

/-! ## A029648.P17456030281808202785

`A029635(eq[0, A052553(n)])`
-/

namespace A029648.P17456030281808202785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029648.P17456030281808202785

namespace A029648

/-- `A029635(eq[0, A052553(n)])` -/
def P17456030281808202785.Spec : Prop :=
  ∀ n, P17456030281808202785.a n = A029648 n

end A029648

/-! ## A029648.P367819111042477906

`A115241(lt[1, A238160(n)])`
-/

namespace A029648.P367819111042477906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238160 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115241 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029648.P367819111042477906

namespace A029648

/-- `A115241(lt[1, A238160(n)])` -/
def P367819111042477906.Spec : Prop :=
  ∀ n, P367819111042477906.a n = A029648 n

end A029648

/-! ## A029648.P4958687027377307220

`A029635(comp[A245300(n)])`
-/

namespace A029648.P4958687027377307220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245300 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A029648.P4958687027377307220

namespace A029648

/-- `A029635(comp[A245300(n)])` -/
def P4958687027377307220.Spec : Prop :=
  ∀ n, P4958687027377307220.a n = A029648 n

end A029648

/-!
# A029649: Numbers to the right of the central elements of the (1,2)-Pascal triangle A029635 that are different from 2.

The programs for A029649, the canonical program `A029649.P9567198299936449511` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029649 has offset 0).

The definition of A029649 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029649.P9567198299936449511

`A029615(n+1)-A014411(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A029649

/-- `A029615(n+1)-A014411(n+1)` -/
def P9567198299936449511.Spec : Prop :=
  ∀ n, P9567198299936449511.a n = A029649 n

theorem P9567198299936449511.correct : P9567198299936449511.Spec := by
  intro n
  simp only [A029649]

end A029649

/-! ## A029649.P1893039411148125826

`A029648(A183569(1+n))`
-/

namespace A029649.P1893039411148125826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029648 (A183569 (1 + n)).toNat

end

end A029649.P1893039411148125826

namespace A029649

/-- `A029648(A183569(1+n))` -/
def P1893039411148125826.Spec : Prop :=
  ∀ n, P1893039411148125826.a n = A029649 n

end A029649

/-! ## A029649.P17826271489521701363

`A097207(eq[0, A169803(n)])`
-/

namespace A029649.P17826271489521701363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029649.P17826271489521701363

namespace A029649

/-- `A097207(eq[0, A169803(n)])` -/
def P17826271489521701363.Spec : Prop :=
  ∀ n, P17826271489521701363.a n = A029649 n

end A029649

/-! ## A029649.P9866557245659306895

`A029635(lt[1, A026729(n)])`
-/

namespace A029649.P9866557245659306895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029649.P9866557245659306895

namespace A029649

/-- `A029635(lt[1, A026729(n)])` -/
def P9866557245659306895.Spec : Prop :=
  ∀ n, P9866557245659306895.a n = A029649 n

end A029649

/-! ## A029649.P4239346501317757087

`A115241(lt[2, A238160(n)])`
-/

namespace A029649.P4239346501317757087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238160 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115241 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029649.P4239346501317757087

namespace A029649

/-- `A115241(lt[2, A238160(n)])` -/
def P4239346501317757087.Spec : Prop :=
  ∀ n, P4239346501317757087.a n = A029649 n

end A029649

/-! ## A029649.P14422492621970565820

`A135226(eq[A061896(n), A103452(n)])`
-/

namespace A029649.P14422492621970565820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135226 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029649.P14422492621970565820

namespace A029649

/-- `A135226(eq[A061896(n), A103452(n)])` -/
def P14422492621970565820.Spec : Prop :=
  ∀ n, P14422492621970565820.a n = A029649 n

end A029649

/-!
# A029650: Odd numbers to the right of the central elements of the (1,2)-Pascal triangle A029635.

The programs for A029650, there is no canonical definition to state claims against.
-/

/-! ## A029650.P7255689372457296453

`A029649(eq[2, A040003(A029649(n))])`
-/

namespace A029650.P7255689372457296453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040003 (A029649 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029649 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029650.P7255689372457296453

/-! ## A029650.P12474080648162865814

`A029648(eq[2, A040080(A029648(n))])`
-/

namespace A029650.P12474080648162865814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040080 (A029648 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029648 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029650.P12474080648162865814

/-! ## A029650.P11390136141893754459

`filter[A029648(n), A000035(#)]`
-/

namespace A029650.P11390136141893754459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029650.P11390136141893754459

/-! ## A029650.P7450137218452533610

`filter[A029649(n), A000035(#)]`
-/

namespace A029650.P7450137218452533610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029650.P7450137218452533610

/-! ## A029650.P6216846401063481812

`filter[A029648(n), A266070(#)]`
-/

namespace A029650.P6216846401063481812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029650.P6216846401063481812

/-!
# A029651: Central elements of the (1,2)-Pascal triangle A029635.

The programs for A029651, the canonical program `A029651.P15671399422369074692` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029651 has offset 0).

The definition of A029651 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029651.P15671399422369074692

`∑{#}[n, A039599(C(n+1, 2)+#)*A000034(#)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029651

/-- `∑{#}[n, A039599(C(n+1, 2)+#)*A000034(#)]` -/
def P15671399422369074692.Spec : Prop :=
  ∀ n, P15671399422369074692.a n = A029651 n

theorem P15671399422369074692.correct : P15671399422369074692.Spec := by
  intro n
  simp only [A029651]

end A029651

/-! ## A029651.P10511979072864966175

`A143398(C(2*n+1, 2)+n)`
-/

namespace A029651.P10511979072864966175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143398 (Nat.choose (2 * n + 1) 2 + n)

end

end A029651.P10511979072864966175

namespace A029651

/-- `A143398(C(2*n+1, 2)+n)` -/
def P10511979072864966175.Spec : Prop :=
  ∀ n, P10511979072864966175.a n = A029651 n

end A029651

/-! ## A029651.P2730355095284227725

`A145460(C(2*n+n+1, 2)+2*n)`
-/

namespace A029651.P2730355095284227725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145460 (Nat.choose (2 * n + n + 1) 2 + 2 * n)

end

end A029651.P2730355095284227725

namespace A029651

/-- `A145460(C(2*n+n+1, 2)+2*n)` -/
def P2730355095284227725.Spec : Prop :=
  ∀ n, P2730355095284227725.a n = A029651 n

end A029651

/-! ## A029651.P13894774795261275864

`(4-2/n)*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A029651.P13894774795261275864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (4 - 2 / (n : ℚ)) * a (n - 1)

end

end A029651.P13894774795261275864

namespace A029651

/-- `(4-2/n)*a(n-1)` -/
def P13894774795261275864.Spec : Prop :=
  ∀ n, P13894774795261275864.a n = (A029651 n : ℚ)

end A029651

/-! ## A029651.P11440369857083192592

`2*(2-n^(-1))*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A029651.P11440369857083192592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * a (n - 1))

end

end A029651.P11440369857083192592

namespace A029651

/-- `2*(2-n^(-1))*a(n-1)` -/
def P11440369857083192592.Spec : Prop :=
  ∀ n, P11440369857083192592.a n = (A029651 n : ℚ)

end A029651

/-! ## A029651.P7280765958395615784

`record[a(n-1)/(floor(n/2)/n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A029651.P7280765958395615784
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P7280765958395615784

namespace A029651

/-- `record[a(n-1)/(floor(n/2)/n-1)]` -/
def P7280765958395615784.Spec : Prop :=
  ∀ n, P7280765958395615784.a n = (A029651 n : ℚ)

end A029651

/-! ## A029651.P11784831914944346350

`∑{#}[n-1, C(n-1, #)*C(n, n-1-#)]+∑{#}[n, C(n, #)*C(n, n-#)]`
-/

namespace A029651.P11784831914944346350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - 1).toNat k * Nat.choose n ((n : ℤ) - 1 - (k : ℤ)).toNat + ∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k * Nat.choose n ((n : ℤ) - (k : ℤ)).toNat

end

end A029651.P11784831914944346350

namespace A029651

/-- `∑{#}[n-1, C(n-1, #)*C(n, n-1-#)]+∑{#}[n, C(n, #)*C(n, n-#)]` -/
def P11784831914944346350.Spec : Prop :=
  ∀ n, (P11784831914944346350.a n : ℤ) = A029651 n

end A029651

/-! ## A029651.P10467955894256839544

`A050168(2*n)`
-/

namespace A029651.P10467955894256839544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 (2 * n)

end

end A029651.P10467955894256839544

namespace A029651

/-- `A050168(2*n)` -/
def P10467955894256839544.Spec : Prop :=
  ∀ n, P10467955894256839544.a n = A029651 n

end A029651

/-! ## A029651.P11256932498027878676

`floor(3*A000984(n)/2)`
-/

namespace A029651.P11256932498027878676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A000984 n : ℚ) / 2)⌋

end

end A029651.P11256932498027878676

namespace A029651

/-- `floor(3*A000984(n)/2)` -/
def P11256932498027878676.Spec : Prop :=
  ∀ n, P11256932498027878676.a n = A029651 n

end A029651

/-! ## A029651.P9741529954041638956

`record[floor(3*A081668(n)/2)]`
-/

namespace A029651.P9741529954041638956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A081668 n : ℚ) / 2)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P9741529954041638956

namespace A029651

/-- `record[floor(3*A081668(n)/2)]` -/
def P9741529954041638956.Spec : Prop :=
  ∀ n, P9741529954041638956.a n = A029651 n

end A029651

/-! ## A029651.P1505553787022547826

`record[3^(n%2)*A001405(n)]`
-/

namespace A029651.P1505553787022547826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A001405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P1505553787022547826

namespace A029651

/-- `record[3^(n%2)*A001405(n)]` -/
def P1505553787022547826.Spec : Prop :=
  ∀ n, P1505553787022547826.a n = A029651 n

end A029651

/-! ## A029651.P15144366635040897071

`(n+1)/2*A120589(n+1)`
-/

namespace A029651.P15144366635040897071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A120589 (n + 1) : ℚ)

end

end A029651.P15144366635040897071

namespace A029651

/-- `(n+1)/2*A120589(n+1)` -/
def P15144366635040897071.Spec : Prop :=
  ∀ n, P15144366635040897071.a n = (A029651 n : ℚ)

end A029651

/-! ## A029651.P3048812293809472136

`floor(3*(n+1)*A000108(n)/2)`
-/

namespace A029651.P3048812293809472136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * (((n + 1 : ℤ) * A000108 n : ℚ) / 2)⌋

end

end A029651.P3048812293809472136

namespace A029651

/-- `floor(3*(n+1)*A000108(n)/2)` -/
def P3048812293809472136.Spec : Prop :=
  ∀ n, P3048812293809472136.a n = A029651 n

end A029651

/-! ## A029651.P4675384967009210456

`record[A050168(A014681(n))]`
-/

namespace A029651.P4675384967009210456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P4675384967009210456

namespace A029651

/-- `record[A050168(A014681(n))]` -/
def P4675384967009210456.Spec : Prop :=
  ∀ n, P4675384967009210456.a n = A029651 n

end A029651

/-! ## A029651.P10342206111482819195

`record[A050168(A018838(n))]`
-/

namespace A029651.P10342206111482819195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 (A018838 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P10342206111482819195

namespace A029651

/-- `record[A050168(A018838(n))]` -/
def P10342206111482819195.Spec : Prop :=
  ∀ n, P10342206111482819195.a n = A029651 n

end A029651

/-! ## A029651.P18236289962450806808

`record[A050168(A083220(n))]`
-/

namespace A029651.P18236289962450806808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 (A083220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P18236289962450806808

namespace A029651

/-- `record[A050168(A083220(n))]` -/
def P18236289962450806808.Spec : Prop :=
  ∀ n, P18236289962450806808.a n = A029651 n

end A029651

/-! ## A029651.P18046277738445186316

`record[A050168(A153733(n))]`
-/

namespace A029651.P18046277738445186316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 (A153733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029651.P18046277738445186316

namespace A029651

/-- `record[A050168(A153733(n))]` -/
def P18046277738445186316.Spec : Prop :=
  ∀ n, P18046277738445186316.a n = A029651 n

end A029651

/-! ## A029651.P16473269421569614390

`A189176(n)+A001791(n)`
-/

namespace A029651.P16473269421569614390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189176 n + A001791 n

end

end A029651.P16473269421569614390

namespace A029651

/-- `A189176(n)+A001791(n)` -/
def P16473269421569614390.Spec : Prop :=
  ∀ n, P16473269421569614390.a n = A029651 n

end A029651

/-! ## A029651.P6080840252419080852

`A265610(n)+A005807(n)`
-/

namespace A029651.P6080840252419080852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265610 n + A005807 n

end

end A029651.P6080840252419080852

namespace A029651

/-- `A265610(n)+A005807(n)` -/
def P6080840252419080852.Spec : Prop :=
  ∀ n, P6080840252419080852.a n = A029651 n

/-- Found by the tactic `unfold_references`. -/
theorem P6080840252419080852.correct : P6080840252419080852.Spec := by
  intro n
  simp only [A029651, Nat.add_sub_cancel, A029651.P6080840252419080852.a, A029651.P15671399422369074692.f1, A029651.P15671399422369074692.a, A000034, A000034.P10773112074177680709.a, A005807, A005807.P17161073048331093725.a, A039599, A039599.P15889498867143993827.a, A265610, A265610.P12741386361720664927.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029651

/-! ## A029651.P13983048495034186440

`A371965(n)+A006134(n)`
-/

namespace A029651.P13983048495034186440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371965 n + A006134 n

end

end A029651.P13983048495034186440

namespace A029651

/-- `A371965(n)+A006134(n)` -/
def P13983048495034186440.Spec : Prop :=
  ∀ n, P13983048495034186440.a n = A029651 n

end A029651

/-!
# A029652: Odd numbers in the (1,2)-Pascal triangle A029635.

The programs for A029652, the canonical program `A029652.P14177949704490592624` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029652 has offset 1).

The definition of A029652 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8347 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029652.P14177949704490592624

`filter[T(n-1,k)+T(n-1,k-1), #%2]` with `a(0)=2, a(1)=1`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029652

/-- `filter[T(n-1,k)+T(n-1,k-1), #%2]` -/
def P14177949704490592624.Spec : Prop :=
  ∀ n, (P14177949704490592624.a n : ℤ) = A029652 (n + 1)

theorem P14177949704490592624.correct : P14177949704490592624.Spec := by
  intro n
  simp only [A029652, Nat.add_sub_cancel]

end A029652

/-! ## A029652.P10301069673137976751

`A097207(A268231(n+1))`
-/

namespace A029652.P10301069673137976751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (A268231 (n + 1)).toNat

end

end A029652.P10301069673137976751

namespace A029652

/-- `A097207(A268231(n+1))` -/
def P10301069673137976751.Spec : Prop :=
  ∀ n, P10301069673137976751.a n = A029652 (n + 1)

end A029652

/-! ## A029652.P5587671889823115706

`filter[A029635(n), #%2]`
-/

namespace A029652.P5587671889823115706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A029652.P5587671889823115706

namespace A029652

/-- `filter[A029635(n), #%2]` -/
def P5587671889823115706.Spec : Prop :=
  ∀ n, P5587671889823115706.a n = A029652 (n + 1)

end A029652

/-! ## A029652.P5695780696763758706

`A029635(lt[0, (3*T(n-1,k-1)+T(n-1,k))%2])` with `a(0)=0, a(1)=1`
-/

namespace A029652.P5695780696763758706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  (3 * SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp f2 n) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029652.P5695780696763758706

namespace A029652

/-- `A029635(lt[0, (3*T(n-1,k-1)+T(n-1,k))%2])` -/
def P5695780696763758706.Spec : Prop :=
  ∀ n, P5695780696763758706.a n = A029652 (n + 1)

end A029652

/-! ## A029652.P13835055557509023252

`filter[A029635(n), A000035(#)]`
-/

namespace A029652.P13835055557509023252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029652.P13835055557509023252

namespace A029652

/-- `filter[A029635(n), A000035(#)]` -/
def P13835055557509023252.Spec : Prop :=
  ∀ n, P13835055557509023252.a n = A029652 (n + 1)

end A029652

/-! ## A029652.P17216401368832150019

`filter[A401743(n), A000035(#)]`
-/

namespace A029652.P17216401368832150019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401743 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029652.P17216401368832150019

namespace A029652

/-- `filter[A401743(n), A000035(#)]` -/
def P17216401368832150019.Spec : Prop :=
  ∀ n, P17216401368832150019.a n = A029652 (n + 1)

end A029652

/-! ## A029652.P8423934818072176779

`filter[A029637(n+1), A000035(#)]`
-/

namespace A029652.P8423934818072176779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029637 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029652.P8423934818072176779

namespace A029652

/-- `filter[A029637(n+1), A000035(#)]` -/
def P8423934818072176779.Spec : Prop :=
  ∀ n, P8423934818072176779.a n = A029652 (n + 1)

end A029652

/-!
# A029653: Numbers in (2,1)-Pascal triangle (by row).

The programs for A029653, the canonical program `A029653.P15740320911286042854` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029653 has offset 0).

The definition of A029653 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029653.P18329504621269205530

`T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=2`
-/

namespace A029653.P18329504621269205530
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A029653.P18329504621269205530

namespace A029653

/-- `T(n-1,k)+T(n-1,k-1)` -/
def P18329504621269205530.Spec : Prop :=
  ∀ n, (P18329504621269205530.a n : ℤ) = A029653 n

end A029653

/-! ## A029653.P14980440266639344389

`T(n-1,k)-floor(-T(n-1,k-1))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A029653.P14980440266639344389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n)

end

end A029653.P14980440266639344389

namespace A029653

/-- `T(n-1,k)-floor(-T(n-1,k-1))` -/
def P14980440266639344389.Spec : Prop :=
  ∀ n, P14980440266639344389.a n = A029653 n

end A029653

/-! ## A029653.P3198649266454459017

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2`
-/

namespace A029653.P3198649266454459017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 2] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n

end

end A029653.P3198649266454459017

namespace A029653

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` -/
def P3198649266454459017.Spec : Prop :=
  ∀ n, (P3198649266454459017.a n : ℤ) = A029653 n

end A029653

/-! ## A029653.P9922695423262112860

`T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))` with `a(0)=1, a(1)=2`
-/

namespace A029653.P9922695423262112860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n)

end

end A029653.P9922695423262112860

namespace A029653

/-- `T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))` -/
def P9922695423262112860.Spec : Prop :=
  ∀ n, P9922695423262112860.a n = A029653 n

end A029653

/-! ## A029653.P6579578748403744905

`abs(Δ[T(n-1,k)-T(n-1,k-1)])` with `a(0)=0, a(1)=-1, a(2)=1, a(3)=0`
-/

namespace A029653.P6579578748403744905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 1, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A029653.P6579578748403744905

namespace A029653

/-- `abs(Δ[T(n-1,k)-T(n-1,k-1)])` -/
def P6579578748403744905.Spec : Prop :=
  ∀ n, P6579578748403744905.a n = A029653 n

end A029653

/-! ## A029653.P12921213037424155979

`T(row(n)-1, col(n))+T(n-1,k-1)` with `a(0)=1, a(1)=2`
-/

namespace A029653.P12921213037424155979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n

end

end A029653.P12921213037424155979

namespace A029653

/-- `T(row(n)-1, col(n))+T(n-1,k-1)` -/
def P12921213037424155979.Spec : Prop :=
  ∀ n, (P12921213037424155979.a n : ℤ) = A029653 n

end A029653

/-! ## A029653.P592619316676524368

`A208510(n+1)+char[∑[n+1]]`
-/

namespace A029653.P592619316676524368
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A029653.P592619316676524368

namespace A029653

/-- `A208510(n+1)+char[∑[n+1]]` -/
def P592619316676524368.Spec : Prop :=
  ∀ n, P592619316676524368.a n = A029653 n

end A029653

/-! ## A029653.P218468384178494626

`2*C(row(n), col(n))-A097805(n)`
-/

namespace A029653.P218468384178494626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - A097805 n

end

end A029653.P218468384178494626

namespace A029653

/-- `2*C(row(n), col(n))-A097805(n)` -/
def P218468384178494626.Spec : Prop :=
  ∀ n, P218468384178494626.a n = A029653 n

/-- Found by the tactic `unfold_references`. -/
theorem P218468384178494626.correct : P218468384178494626.Spec := by
  intro n
  simp only [A029653, Nat.add_sub_cancel, A029653.P218468384178494626.a, A029653.P15740320911286042854.a, A028326, A028326.P7676793339942299677.a, A097805, A097805.P1755176267250853107.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029653

/-! ## A029653.P15740320911286042854

`A028326(n)-A097805(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029653

/-- `A028326(n)-A097805(n)` -/
def P15740320911286042854.Spec : Prop :=
  ∀ n, P15740320911286042854.a n = A029653 n

theorem P15740320911286042854.correct : P15740320911286042854.Spec := by
  intro n
  simp only [A029653]

end A029653

/-! ## A029653.P14149744229028183444

`A029635(n)-A112467(n)`
-/

namespace A029653.P14149744229028183444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 n - A112467 n

end

end A029653.P14149744229028183444

namespace A029653

/-- `A029635(n)-A112467(n)` -/
def P14149744229028183444.Spec : Prop :=
  ∀ n, P14149744229028183444.a n = A029653 n

end A029653

/-! ## A029653.P6071765120976511751

`A134636(n)-A053207(n)`
-/

namespace A029653.P6071765120976511751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134636 n - A053207 n

end

end A029653.P6071765120976511751

namespace A029653

/-- `A134636(n)-A053207(n)` -/
def P6071765120976511751.Spec : Prop :=
  ∀ n, P6071765120976511751.a n = A029653 n

end A029653

/-! ## A029653.P4970276521166169899

`A128710(n)-A127952(n)`
-/

namespace A029653.P4970276521166169899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128710 n - A127952 n

end

end A029653.P4970276521166169899

namespace A029653

/-- `A128710(n)-A127952(n)` -/
def P4970276521166169899.Spec : Prop :=
  ∀ n, P4970276521166169899.a n = A029653 n

end A029653

/-! ## A029653.P7103146777591040553

`A007318(n)-∑[A008482(n)]`
-/

namespace A029653.P7103146777591040553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029653.P7103146777591040553

namespace A029653

/-- `A007318(n)-∑[A008482(n)]` -/
def P7103146777591040553.Spec : Prop :=
  ∀ n, P7103146777591040553.a n = A029653 n

end A029653

/-! ## A029653.P5889610164367569680

`A097805(n+1)+A007318(n)`
-/

namespace A029653.P5889610164367569680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (n + 1) + A007318 n

end

end A029653.P5889610164367569680

namespace A029653

/-- `A097805(n+1)+A007318(n)` -/
def P5889610164367569680.Spec : Prop :=
  ∀ n, P5889610164367569680.a n = A029653 n

end A029653

/-! ## A029653.P13341778017751125346

`A093560(n)-A097805(n+1)`
-/

namespace A029653.P13341778017751125346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093560 n - A097805 (n + 1)

end

end A029653.P13341778017751125346

namespace A029653

/-- `A093560(n)-A097805(n+1)` -/
def P13341778017751125346.Spec : Prop :=
  ∀ n, P13341778017751125346.a n = A029653 n

end A029653

/-! ## A029653.P7801963855520061313

`A208659(n+1)/A059268(n)`
-/

namespace A029653.P7801963855520061313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208659 (n + 1) : ℚ) / (A059268 n : ℚ)

end

end A029653.P7801963855520061313

namespace A029653

/-- `A208659(n+1)/A059268(n)` -/
def P7801963855520061313.Spec : Prop :=
  ∀ n, P7801963855520061313.a n = (A029653 n : ℚ)

end A029653

/-! ## A029653.P6670036884107410794

`(A093560(n)+A007318(n))/2`
-/

namespace A029653.P6670036884107410794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093560 n + A007318 n : ℚ) / 2

end

end A029653.P6670036884107410794

namespace A029653

/-- `(A093560(n)+A007318(n))/2` -/
def P6670036884107410794.Spec : Prop :=
  ∀ n, P6670036884107410794.a n = (A029653 n : ℚ)

end A029653

/-! ## A029653.P7802254519261872581

`(A071919(n)+A029618(n))/2`
-/

namespace A029653.P7802254519261872581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071919 n + A029618 n : ℚ) / 2

end

end A029653.P7802254519261872581

namespace A029653

/-- `(A071919(n)+A029618(n))/2` -/
def P7802254519261872581.Spec : Prop :=
  ∀ n, P7802254519261872581.a n = (A029653 n : ℚ)

end A029653

/-! ## A029653.P11033628028325032133

`2*A007318(n)-A097805(n)`
-/

namespace A029653.P11033628028325032133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007318 n - A097805 n

end

end A029653.P11033628028325032133

namespace A029653

/-- `2*A007318(n)-A097805(n)` -/
def P11033628028325032133.Spec : Prop :=
  ∀ n, P11033628028325032133.a n = A029653 n

/-- Found by the tactic `unfold_references`. -/
theorem P11033628028325032133.correct : P11033628028325032133.Spec := by
  intro n
  simp only [A029653, Nat.add_sub_cancel, A029653.P11033628028325032133.a, A029653.P15740320911286042854.a, A007318, A007318.P11755526479805562006.a, A028326, A028326.P7676793339942299677.a, A097805, A097805.P1755176267250853107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029653

/-! ## A029653.P11663780122911695216

`2*A093560(n)-A093561(n)`
-/

namespace A029653.P11663780122911695216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A093560 n - A093561 n

end

end A029653.P11663780122911695216

namespace A029653

/-- `2*A093560(n)-A093561(n)` -/
def P11663780122911695216.Spec : Prop :=
  ∀ n, P11663780122911695216.a n = A029653 n

end A029653

/-!
# A029654: Distinct numbers in the (2,1)-Pascal triangle A029653.

The programs for A029654, there is no canonical definition to state claims against.
-/

/-! ## A029654.P14587673847535149787

`fo[A064360(n+1)-1]+1`
-/

namespace A029654.P14587673847535149787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064360 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A029654.P14587673847535149787

/-!
# A029655: Numbers in the (2,1)-Pascal triangle A029653 that are different from 2.

The programs for A029655, the canonical program `A029655.P14912270738703485013` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029655 has offset 0).

The definition of A029655 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029655.P9063037138408026496

`A110813(row(C(n, 2)))`
-/

namespace A029655.P9063037138408026496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.triRow (Nat.choose n 2))

end

end A029655.P9063037138408026496

namespace A029655

/-- `A110813(row(C(n, 2)))` -/
def P9063037138408026496.Spec : Prop :=
  ∀ n, P9063037138408026496.a n = A029655 n

end A029655

/-! ## A029655.P3158686791232408761

`A029656(1+n)-char[∑[n]]`
-/

namespace A029655.P3158686791232408761
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (1 + n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A029655.P3158686791232408761

namespace A029655

/-- `A029656(1+n)-char[∑[n]]` -/
def P3158686791232408761.Spec : Prop :=
  ∀ n, P3158686791232408761.a n = A029655 n

end A029655

/-! ## A029655.P12620728169079255949

`A325191(n)+C(row(n), col(n))`
-/

namespace A029655.P12620728169079255949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325191 n + (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A029655.P12620728169079255949

namespace A029655

/-- `A325191(n)+C(row(n), col(n))` -/
def P12620728169079255949.Spec : Prop :=
  ∀ n, P12620728169079255949.a n = A029655 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12620728169079255949.correct : P12620728169079255949.Spec := by
  sequence_tactic Tactics.offset_window_closers [A029655] [A029655.P12620728169079255949.a, A029655.P14912270738703485013.a] []

end A029655

/-! ## A029655.P14912270738703485013

`A325191(n)+A007318(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029655

/-- `A325191(n)+A007318(n)` -/
def P14912270738703485013.Spec : Prop :=
  ∀ n, P14912270738703485013.a n = A029655 n

theorem P14912270738703485013.correct : P14912270738703485013.Spec := by
  intro n
  simp only [A029655]

end A029655

/-! ## A029655.P10648662068829661268

`A029656(n+1)/A035214(n)`
-/

namespace A029655.P10648662068829661268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029656 (n + 1) : ℚ) / (A035214 n : ℚ)

end

end A029655.P10648662068829661268

namespace A029655

/-- `A029656(n+1)/A035214(n)` -/
def P10648662068829661268.Spec : Prop :=
  ∀ n, P10648662068829661268.a n = (A029655 n : ℚ)

end A029655

/-! ## A029655.P5479086416813325202

`gcd(A010816(n), A029656(n+1))`
-/

namespace A029655.P5479086416813325202
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010816 n) (A029656 (n + 1))

end

end A029655.P5479086416813325202

namespace A029655

/-- `gcd(A010816(n), A029656(n+1))` -/
def P5479086416813325202.Spec : Prop :=
  ∀ n, (P5479086416813325202.a n : ℤ) = A029655 n

end A029655

/-! ## A029655.P12407092147736313034

`A097207(A002024(n+1)²-n)`
-/

namespace A029655.P12407092147736313034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097207 (A002024 (n + 1) ^ 2 - (n : ℤ)).toNat

end

end A029655.P12407092147736313034

namespace A029655

/-- `A097207(A002024(n+1)²-n)` -/
def P12407092147736313034.Spec : Prop :=
  ∀ n, P12407092147736313034.a n = A029655 n

end A029655

/-! ## A029655.P252729041592997183

`A029656(n+1)/(A010054(n)+1)`
-/

namespace A029655.P252729041592997183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029656 (n + 1) : ℚ) / (A010054 n + 1 : ℚ)

end

end A029655.P252729041592997183

namespace A029655

/-- `A029656(n+1)/(A010054(n)+1)` -/
def P252729041592997183.Spec : Prop :=
  ∀ n, P252729041592997183.a n = (A029655 n : ℚ)

end A029655

/-! ## A029655.P5257910103725975971

`a(A008683(n)²)*A110813(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A029655.P5257910103725975971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (A008683 n ^ 2).toNat * A110813 (n - 1)

end

end A029655.P5257910103725975971

namespace A029655

/-- `a(A008683(n)²)*A110813(n-1)` -/
def P5257910103725975971.Spec : Prop :=
  ∀ n, P5257910103725975971.a n = A029655 n

end A029655

/-! ## A029655.P2234816492399164811

`A007318(n)+A074909(n)-A010054(n)`
-/

namespace A029655.P2234816492399164811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A074909 n - A010054 n)

end

end A029655.P2234816492399164811

namespace A029655

/-- `A007318(n)+A074909(n)-A010054(n)` -/
def P2234816492399164811.Spec : Prop :=
  ∀ n, P2234816492399164811.a n = A029655 n

/-- Found by the tactic `unfold_references`. -/
theorem P2234816492399164811.correct : P2234816492399164811.Spec := by
  intro n
  simp only [A029655, Nat.add_sub_cancel, A029655.P2234816492399164811.a, A029655.P14912270738703485013.a, A007318, A007318.P11755526479805562006.a, A010054, A010054.P18347828677204923252.a, A074909, A074909.P6402560185863182536.a, A325191, A325191.P1948114789834443761.a, A005369, A005369.P10796159359873341658.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029655

/-! ## A029655.P17619284450842653217

`A074909(n)+A124927(n)-A007318(n)`
-/

namespace A029655.P17619284450842653217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n + (A124927 n - A007318 n)

end

end A029655.P17619284450842653217

namespace A029655

/-- `A074909(n)+A124927(n)-A007318(n)` -/
def P17619284450842653217.Spec : Prop :=
  ∀ n, P17619284450842653217.a n = A029655 n

end A029655

/-! ## A029655.P3568733420127564732

`A074909(n)+A124928(n)-A124927(n)`
-/

namespace A029655.P3568733420127564732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n + (A124928 n - A124927 n)

end

end A029655.P3568733420127564732

namespace A029655

/-- `A074909(n)+A124928(n)-A124927(n)` -/
def P3568733420127564732.Spec : Prop :=
  ∀ n, P3568733420127564732.a n = A029655 n

end A029655

/-! ## A029655.P13491663665474609326

`A074909(n)+A134065(n)-A134059(n)`
-/

namespace A029655.P13491663665474609326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n + (A134065 n - A134059 n)

end

end A029655.P13491663665474609326

namespace A029655

/-- `A074909(n)+A134065(n)-A134059(n)` -/
def P13491663665474609326.Spec : Prop :=
  ∀ n, P13491663665474609326.a n = A029655 n

end A029655

/-! ## A029655.P16368982358629489146

`A029637(A061579(n)+2)`
-/

namespace A029655.P16368982358629489146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029637 (A061579 n + 2).toNat

end

end A029655.P16368982358629489146

namespace A029655

/-- `A029637(A061579(n)+2)` -/
def P16368982358629489146.Spec : Prop :=
  ∀ n, P16368982358629489146.a n = A029655 n

end A029655

/-! ## A029655.P11760066684612981706

`A208510(A080036(n))`
-/

namespace A029655.P11760066684612981706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (A080036 n).toNat

end

end A029655.P11760066684612981706

namespace A029655

/-- `A208510(A080036(n))` -/
def P11760066684612981706.Spec : Prop :=
  ∀ n, P11760066684612981706.a n = A029655 n

end A029655

/-! ## A029655.P2097397490154220688

`A181440(A029656(n+1))`
-/

namespace A029655.P2097397490154220688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A029656 (n + 1)).toNat

end

end A029655.P2097397490154220688

namespace A029655

/-- `A181440(A029656(n+1))` -/
def P2097397490154220688.Spec : Prop :=
  ∀ n, P2097397490154220688.a n = A029655 n

end A029655

/-!
# A029656: Numbers in the (2,1)-Pascal triangle A029653 that are different from 1.

The programs for A029656, the canonical program `A029656.P13202918215397249679` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029656 has offset 1).

The definition of A029656 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029656.P15135423590314790674

`Δ[row(n)]+T(n-1,k)+T(n-1,k-1)` with `a(0)=2`
-/

namespace A029656.P15135423590314790674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A029656.P15135423590314790674

namespace A029656

/-- `Δ[row(n)]+T(n-1,k)+T(n-1,k-1)` -/
def P15135423590314790674.Spec : Prop :=
  ∀ n, P15135423590314790674.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P11209443273138570774

`T(n-1,k-1)+floor(sqrt(T(n-1,k)²+1))` with `a(0)=2`
-/

namespace A029656.P11209443273138570774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUpLeft a n + Nat.sqrt (SequenceMachineLib.triUp a n ^ 2 + 1)

end

end A029656.P11209443273138570774

namespace A029656

/-- `T(n-1,k-1)+floor(sqrt(T(n-1,k)²+1))` -/
def P11209443273138570774.Spec : Prop :=
  ∀ n, (P11209443273138570774.a n : ℤ) = A029656 (n + 1)

end A029656

/-! ## A029656.P9255811179934481599

`round(sqrt(T(n-1,k)²+1))+T(n-1,k-1)` with `a(0)=2`
-/

namespace A029656.P9255811179934481599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (SequenceMachineLib.triUp a n ^ 2 + 1 : ℝ)) + SequenceMachineLib.triUpLeft a n

end

end A029656.P9255811179934481599

namespace A029656

/-- `round(sqrt(T(n-1,k)²+1))+T(n-1,k-1)` -/
def P9255811179934481599.Spec : Prop :=
  ∀ n, P9255811179934481599.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P11663012833600956613

`char[∑[n-1]]+T(n-1,k)+T(n-1,k-1)` with `a(0)=2`
-/

namespace A029656.P11663012833600956613
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A029656.P11663012833600956613

namespace A029656

/-- `char[∑[n-1]]+T(n-1,k)+T(n-1,k-1)` -/
def P11663012833600956613.Spec : Prop :=
  ∀ n, (P11663012833600956613.a n : ℤ) = A029656 (n + 1)

end A029656

/-! ## A029656.P632004873663258646

`char[∑[n+2]]+T(n-1,k-1)+T(n-1,k)` with `a(0)=2`
-/

namespace A029656.P632004873663258646
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A029656.P632004873663258646

namespace A029656

/-- `char[∑[n+2]]+T(n-1,k-1)+T(n-1,k)` -/
def P632004873663258646.Spec : Prop :=
  ∀ n, (P632004873663258646.a n : ℤ) = A029656 (n + 1)

end A029656

/-! ## A029656.P17734990623906960552

`Δ[comp[∑[n]]-n]²+T(n-1,k-1)+T(n-1,k)` with `a(0)=2`
-/

namespace A029656.P17734990623906960552
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (f1 (n + 1) - f1 n) ^ 2 + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A029656.P17734990623906960552

namespace A029656

/-- `Δ[comp[∑[n]]-n]²+T(n-1,k-1)+T(n-1,k)` -/
def P17734990623906960552.Spec : Prop :=
  ∀ n, P17734990623906960552.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P13357245691115567572

`C(row(n)+1, col(n))+C(row(n), col(n))`
-/

namespace A029656.P13357245691115567572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n) + Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A029656.P13357245691115567572

namespace A029656

/-- `C(row(n)+1, col(n))+C(row(n), col(n))` -/
def P13357245691115567572.Spec : Prop :=
  ∀ n, (P13357245691115567572.a n : ℤ) = A029656 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13357245691115567572.correct : P13357245691115567572.Spec := by
  intro n
  simp only [A029656, Nat.add_sub_cancel, A029656.P13357245691115567572.a, A029656.P13202918215397249679.a, A007318, A007318.P11755526479805562006.a, A074909, A074909.P6402560185863182536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029656

/-! ## A029656.P1569980478614743342

`(T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k)))/2` with `a(0)=2`
-/

namespace A029656.P1569980478614743342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (SequenceMachineLib.triAt a (SequenceMachineLib.roundAway (SequenceMachineLib.triUp a n)) (SequenceMachineLib.roundAway (2 * SequenceMachineLib.triUp a n)) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)) / 2

end

end A029656.P1569980478614743342

namespace A029656

/-- `(T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k)))/2` -/
def P1569980478614743342.Spec : Prop :=
  ∀ n, P1569980478614743342.a n = (A029656 (n + 1) : ℚ)

end A029656

/-! ## A029656.P15773550682324274030

`Δ[round(sqrt(2*n+1))]+2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=2`
-/

namespace A029656.P15773550682324274030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (n + 1) - f1 n + (2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n))

end

end A029656.P15773550682324274030

namespace A029656

/-- `Δ[round(sqrt(2*n+1))]+2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P15773550682324274030.Spec : Prop :=
  ∀ n, P15773550682324274030.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P7921878198811333608

`A029653(n)+T(n-1,k-1)` with `a(0)=2`
-/

namespace A029656.P7921878198811333608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A029653 n + SequenceMachineLib.triUpLeft a n

end

end A029656.P7921878198811333608

namespace A029656

/-- `A029653(n)+T(n-1,k-1)` -/
def P7921878198811333608.Spec : Prop :=
  ∀ n, P7921878198811333608.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P5039024857519333756

`A029655(n)+char[∑[n]]`
-/

namespace A029656.P5039024857519333756
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A029656.P5039024857519333756

namespace A029656

/-- `A029655(n)+char[∑[n]]` -/
def P5039024857519333756.Spec : Prop :=
  ∀ n, P5039024857519333756.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P14195501121175064576

`A074909(n)+C(row(n), col(n))`
-/

namespace A029656.P14195501121175064576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n + (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A029656.P14195501121175064576

namespace A029656

/-- `A074909(n)+C(row(n), col(n))` -/
def P14195501121175064576.Spec : Prop :=
  ∀ n, P14195501121175064576.a n = A029656 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14195501121175064576.correct : P14195501121175064576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029656] [A029656.P14195501121175064576.a, A029656.P13202918215397249679.a] [A007318, A007318.P11755526479805562006.a, A074909, A074909.P6402560185863182536.a]

end A029656

/-! ## A029656.P5957391038202199278

`A007318(n)+C(row(n)+1, col(n))`
-/

namespace A029656.P5957391038202199278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n) : ℤ)

end

end A029656.P5957391038202199278

namespace A029656

/-- `A007318(n)+C(row(n)+1, col(n))` -/
def P5957391038202199278.Spec : Prop :=
  ∀ n, P5957391038202199278.a n = A029656 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5957391038202199278.correct : P5957391038202199278.Spec := by
  intro n
  simp only [A029656, Nat.add_sub_cancel, A029656.P5957391038202199278.a, A029656.P13202918215397249679.a, A007318, A007318.P11755526479805562006.a, A074909, A074909.P6402560185863182536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029656

/-! ## A029656.P13202918215397249679

`A074909(n)+A007318(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029656

/-- `A074909(n)+A007318(n)` -/
def P13202918215397249679.Spec : Prop :=
  ∀ n, P13202918215397249679.a n = A029656 (n + 1)

theorem P13202918215397249679.correct : P13202918215397249679.Spec := by
  intro n
  simp only [A029656, Nat.add_sub_cancel]

end A029656

/-! ## A029656.P16259933304252905345

`A156644(n)+A051597(n)`
-/

namespace A029656.P16259933304252905345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156644 n + A051597 n

end

end A029656.P16259933304252905345

namespace A029656

/-- `A156644(n)+A051597(n)` -/
def P16259933304252905345.Spec : Prop :=
  ∀ n, P16259933304252905345.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P11927379249871160457

`A181971(n)+A035317(n)`
-/

namespace A029656.P11927379249871160457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181971 n + A035317 n

end

end A029656.P11927379249871160457

namespace A029656

/-- `A181971(n)+A035317(n)` -/
def P11927379249871160457.Spec : Prop :=
  ∀ n, P11927379249871160457.a n = A029656 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11927379249871160457.correct : P11927379249871160457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029656] [A029656.P11927379249871160457.a, A029656.P13202918215397249679.a] [A007318, A007318.P11755526479805562006.a, A035317, A035317.P15945536660630351488.a, A074909, A074909.P6402560185863182536.a, A181971, A181971.P16449568019096670207.a, A038722, A038722.P244822054879230948.a, A128176, A128176.P3128641014163871211.a, A129690, A129690.P14713627052820705592.a, A103451, A103451.P17979688990469160940.f1, A103451.P17979688990469160940.a, A135230, A135230.P16654454892736620254.a]

end A029656

/-! ## A029656.P18441901600536875612

`A198321(n)+A134058(n)`
-/

namespace A029656.P18441901600536875612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198321 n + A134058 n

end

end A029656.P18441901600536875612

namespace A029656

/-- `A198321(n)+A134058(n)` -/
def P18441901600536875612.Spec : Prop :=
  ∀ n, P18441901600536875612.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P9042830054215953108

`A210381(n)+A129994(n)`
-/

namespace A029656.P9042830054215953108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210381 n + A129994 n

end

end A029656.P9042830054215953108

namespace A029656

/-- `A210381(n)+A129994(n)` -/
def P9042830054215953108.Spec : Prop :=
  ∀ n, P9042830054215953108.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P4605113756928149460

`A028263(n)-A135278(n)`
-/

namespace A029656.P4605113756928149460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028263 n - A135278 n

end

end A029656.P4605113756928149460

namespace A029656

/-- `A028263(n)-A135278(n)` -/
def P4605113756928149460.Spec : Prop :=
  ∀ n, P4605113756928149460.a n = A029656 (n + 1)

end A029656

/-! ## A029656.P6806652450072025294

`A029655(n)*A035214(n)`
-/

namespace A029656.P6806652450072025294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 n * A035214 n

end

end A029656.P6806652450072025294

namespace A029656

/-- `A029655(n)*A035214(n)` -/
def P6806652450072025294.Spec : Prop :=
  ∀ n, P6806652450072025294.a n = A029656 (n + 1)

end A029656

/-!
# A029657: Odd numbers in (2,1)-Pascal triangle A029653 that are different from 1.

The programs for A029657, the canonical program `A029657.P10201678815065626017` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029657 has offset 0).

The definition of A029657 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9473 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029657.P10201678815065626017

`A029669(lt[1, A029669(n)])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029657

/-- `A029669(lt[1, A029669(n)])` -/
def P10201678815065626017.Spec : Prop :=
  ∀ n, P10201678815065626017.a n = A029657 n

theorem P10201678815065626017.correct : P10201678815065626017.Spec := by
  intro n
  simp only [A029657]

end A029657

/-! ## A029657.P3176559075904644145

`A029656(eq[1, A029656(n+1)%2]+1)`
-/

namespace A029657.P3176559075904644145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029656 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A029657.P3176559075904644145

namespace A029657

/-- `A029656(eq[1, A029656(n+1)%2]+1)` -/
def P3176559075904644145.Spec : Prop :=
  ∀ n, P3176559075904644145.a n = A029657 n

end A029657

/-! ## A029657.P4600930330394098183

`A110813(eq[1, A050600(n)])`
-/

namespace A029657.P4600930330394098183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029657.P4600930330394098183

namespace A029657

/-- `A110813(eq[1, A050600(n)])` -/
def P4600930330394098183.Spec : Prop :=
  ∀ n, P4600930330394098183.a n = A029657 n

end A029657

/-! ## A029657.P1970521038842985382

`filter[A029669(n), A347523(#)]`
-/

namespace A029657.P1970521038842985382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029669 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A029657.P1970521038842985382

namespace A029657

/-- `filter[A029669(n), A347523(#)]` -/
def P1970521038842985382.Spec : Prop :=
  ∀ n, P1970521038842985382.a n = A029657 n

end A029657

/-! ## A029657.P14328631315061407638

`filter[A029653(n), A266070(#)]`
-/

namespace A029657.P14328631315061407638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029657.P14328631315061407638

namespace A029657

/-- `filter[A029653(n), A266070(#)]` -/
def P14328631315061407638.Spec : Prop :=
  ∀ n, P14328631315061407638.a n = A029657 n

end A029657

/-! ## A029657.P15802149201679523822

`filter[A029655(n), A266070(#)]`
-/

namespace A029657.P15802149201679523822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029657.P15802149201679523822

namespace A029657

/-- `filter[A029655(n), A266070(#)]` -/
def P15802149201679523822.Spec : Prop :=
  ∀ n, P15802149201679523822.a n = A029657 n

end A029657

/-! ## A029657.P16433888610593966647

`filter[A029669(n), A266070(#)]`
-/

namespace A029657.P16433888610593966647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029669 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029657.P16433888610593966647

namespace A029657

/-- `filter[A029669(n), A266070(#)]` -/
def P16433888610593966647.Spec : Prop :=
  ∀ n, P16433888610593966647.a n = A029657 n

end A029657

/-! ## A029657.P11361820649487991294

`filter[A029655(n), A266719(#)]`
-/

namespace A029657.P11361820649487991294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A029657.P11361820649487991294

namespace A029657

/-- `filter[A029655(n), A266719(#)]` -/
def P11361820649487991294.Spec : Prop :=
  ∀ n, P11361820649487991294.a n = A029657 n

end A029657

/-! ## A029657.P11690700380968045243

`filter[A029669(n), A266719(#)]`
-/

namespace A029657.P11690700380968045243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029669 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A029657.P11690700380968045243

namespace A029657

/-- `filter[A029669(n), A266719(#)]` -/
def P11690700380968045243.Spec : Prop :=
  ∀ n, P11690700380968045243.a n = A029657 n

end A029657

/-! ## A029657.P16453396354505518235

`filter[A029669(n), A267155(#)]`
-/

namespace A029657.P16453396354505518235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029669 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A029657.P16453396354505518235

namespace A029657

/-- `filter[A029669(n), A267155(#)]` -/
def P16453396354505518235.Spec : Prop :=
  ∀ n, P16453396354505518235.a n = A029657 n

end A029657

/-!
# A029658: Even numbers in the (2,1)-Pascal triangle A029653.

The programs for A029658, the canonical program `A029658.P12151531906077078320` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029658 has offset 0).

The definition of A029658 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7729 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029658.P17501370791977944483

`filter[T(n-1,k-1)+T(n-1,k), (-1)^#]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A029658.P17501370791977944483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1) ^ f1 j = 1) n)

end

end A029658.P17501370791977944483

namespace A029658

/-- `filter[T(n-1,k-1)+T(n-1,k), (-1)^#]` -/
def P17501370791977944483.Spec : Prop :=
  ∀ n, (P17501370791977944483.a n : ℤ) = A029658 n

end A029658

/-! ## A029658.P622949683677053104

`2*A051428(n)`
-/

namespace A029658.P622949683677053104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051428 n

end

end A029658.P622949683677053104

namespace A029658

/-- `2*A051428(n)` -/
def P622949683677053104.Spec : Prop :=
  ∀ n, P622949683677053104.a n = A029658 n

end A029658

/-! ## A029658.P7297837111312703906

`A051428(abs(1-n)+1)+A051428(n)`
-/

namespace A029658.P7297837111312703906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051428 (|1 - (n : ℤ)| + 1).toNat + A051428 n

end

end A029658.P7297837111312703906

namespace A029658

/-- `A051428(abs(1-n)+1)+A051428(n)` -/
def P7297837111312703906.Spec : Prop :=
  ∀ n, P7297837111312703906.a n = A029658 n

end A029658

/-! ## A029658.P12151531906077078320

`filter[A029653(n), (-1)^#]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029658

/-- `filter[A029653(n), (-1)^#]` -/
def P12151531906077078320.Spec : Prop :=
  ∀ n, P12151531906077078320.a n = A029658 n

theorem P12151531906077078320.correct : P12151531906077078320.Spec := by
  intro n
  simp only [A029658]

end A029658

/-! ## A029658.P391874194562630389

`A051428(n)+A051428(n)%A051423(n+1)`
-/

namespace A029658.P391874194562630389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051428 n + Int.tmod (A051428 n) (A051423 (n + 1))

end

end A029658.P391874194562630389

namespace A029658

/-- `A051428(n)+A051428(n)%A051423(n+1)` -/
def P391874194562630389.Spec : Prop :=
  ∀ n, P391874194562630389.a n = A029658 n

end A029658

/-! ## A029658.P17419553780427738417

`A004277(A051428(n))`
-/

namespace A029658.P17419553780427738417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A051428 n).toNat

end

end A029658.P17419553780427738417

namespace A029658

/-- `A004277(A051428(n))` -/
def P17419553780427738417.Spec : Prop :=
  ∀ n, P17419553780427738417.a n = A029658 n

end A029658

/-! ## A029658.P14776629710155091252

`filter[A029656(n+1), A059841(#)]`
-/

namespace A029658.P14776629710155091252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A029658.P14776629710155091252

namespace A029658

/-- `filter[A029656(n+1), A059841(#)]` -/
def P14776629710155091252.Spec : Prop :=
  ∀ n, P14776629710155091252.a n = A029658 n

end A029658

/-! ## A029658.P9258672785931128109

`filter[A029656(n+1), A135528(#)]`
-/

namespace A029658.P9258672785931128109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A029658.P9258672785931128109

namespace A029658

/-- `filter[A029656(n+1), A135528(#)]` -/
def P9258672785931128109.Spec : Prop :=
  ∀ n, P9258672785931128109.a n = A029658 n

end A029658

/-! ## A029658.P4832312808058847762

`filter[A029656(n+1), A266591(#)]`
-/

namespace A029658.P4832312808058847762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A029658.P4832312808058847762

namespace A029658

/-- `filter[A029656(n+1), A266591(#)]` -/
def P4832312808058847762.Spec : Prop :=
  ∀ n, P4832312808058847762.a n = A029658 n

end A029658

/-!
# A029659: Even numbers in the (2,1)-Pascal triangle A029653 that are different from 2.

The programs for A029659, the canonical program `A029659.P14042741699956388996` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029659 has offset 0).

The definition of A029659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029659.P14531537038279406860

`2*A051429(n)`
-/

namespace A029659.P14531537038279406860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051429 n

end

end A029659.P14531537038279406860

namespace A029659

/-- `2*A051429(n)` -/
def P14531537038279406860.Spec : Prop :=
  ∀ n, P14531537038279406860.a n = A029659 n

end A029659

/-! ## A029659.P677441704246776413

`2*(A051434(n)-sqrt(A014727(n)))`
-/

namespace A029659.P677441704246776413
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((A051434 n : ℝ) - Real.sqrt (A014727 n : ℝ))

end

end A029659.P677441704246776413

namespace A029659

/-- `2*(A051434(n)-sqrt(A014727(n)))` -/
def P677441704246776413.Spec : Prop :=
  ∀ n, P677441704246776413.a n = (A029659 n : ℝ)

end A029659

/-! ## A029659.P7273149658432841496

`2*(A051434(n)-A014428(n+1))`
-/

namespace A029659.P7273149658432841496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051434 n - A014428 (n + 1))

end

end A029659.P7273149658432841496

namespace A029659

/-- `2*(A051434(n)-A014428(n+1))` -/
def P7273149658432841496.Spec : Prop :=
  ∀ n, P7273149658432841496.a n = A029659 n

end A029659

/-! ## A029659.P14042741699956388996

`A029607(n+1)-2*A014428(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029659

/-- `A029607(n+1)-2*A014428(n+1)` -/
def P14042741699956388996.Spec : Prop :=
  ∀ n, P14042741699956388996.a n = A029659 n

theorem P14042741699956388996.correct : P14042741699956388996.Spec := by
  intro n
  simp only [A029659]

end A029659

/-! ## A029659.P2917745558940253339

`A029656(A268232(n+1)+2)`
-/

namespace A029659.P2917745558940253339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (A268232 (n + 1) + 2).toNat

end

end A029659.P2917745558940253339

namespace A029659

/-- `A029656(A268232(n+1)+2)` -/
def P2917745558940253339.Spec : Prop :=
  ∀ n, P2917745558940253339.a n = A029659 n

end A029659

/-! ## A029659.P1224438298981304082

`A110813(A268232(n+1))`
-/

namespace A029659.P1224438298981304082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (A268232 (n + 1)).toNat

end

end A029659.P1224438298981304082

namespace A029659

/-- `A110813(A268232(n+1))` -/
def P1224438298981304082.Spec : Prop :=
  ∀ n, P1224438298981304082.a n = A029659 n

end A029659

/-! ## A029659.P12462760166483461568

`A029607(n+1)-A134058(A268232(n+1))`
-/

namespace A029659.P12462760166483461568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029607 (n + 1) - A134058 (A268232 (n + 1)).toNat

end

end A029659.P12462760166483461568

namespace A029659

/-- `A029607(n+1)-A134058(A268232(n+1))` -/
def P12462760166483461568.Spec : Prop :=
  ∀ n, P12462760166483461568.a n = A029659 n

end A029659

/-! ## A029659.P9306922937810537828

`2*(A051597(A268232(n+1))-A051468(n))`
-/

namespace A029659.P9306922937810537828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A051597 (A268232 (n + 1)).toNat - A051468 n)

end

end A029659.P9306922937810537828

namespace A029659

/-- `2*(A051597(A268232(n+1))-A051468(n))` -/
def P9306922937810537828.Spec : Prop :=
  ∀ n, P9306922937810537828.a n = A029659 n

end A029659

/-! ## A029659.P12806030767766444232

`filter[A208510(n+1), (-1)^#]`
-/

namespace A029659.P12806030767766444232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1 : ℚ) ^ (f1 j : ℤ) = 1) n)

end

end A029659.P12806030767766444232

namespace A029659

/-- `filter[A208510(n+1), (-1)^#]` -/
def P12806030767766444232.Spec : Prop :=
  ∀ n, P12806030767766444232.a n = A029659 n

end A029659

/-! ## A029659.P17716056717963137177

`filter[A029658(n), A005171(#)]`
-/

namespace A029659.P17716056717963137177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A029659.P17716056717963137177

namespace A029659

/-- `filter[A029658(n), A005171(#)]` -/
def P17716056717963137177.Spec : Prop :=
  ∀ n, P17716056717963137177.a n = A029659 n

end A029659

/-!
# A029660: Distinct odd numbers in (2,1)-Pascal triangle A029653.

The programs for A029660, there is no canonical definition to state claims against.
-/

/-! ## A029660.P17864722263884043373

`filter[A029654(n+1), A000035(#)]`
-/

namespace A029660.P17864722263884043373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029654 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029660.P17864722263884043373

/-!
# A029661: Even numbers to the right of the central numbers of the (2,1)-Pascal triangle A029653.

The programs for A029661, the canonical program `A029661.P15382218229631797000` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029661 has offset 0).

The definition of A029661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029661.P15382218229631797000

`2*A051430(n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A029661

/-- `2*A051430(n)` -/
def P15382218229631797000.Spec : Prop :=
  ∀ n, P15382218229631797000.a n = A029661 n

theorem P15382218229631797000.correct : P15382218229631797000.Spec := by
  intro n
  simp only [A029661]

end A029661

/-! ## A029661.P8152516967213877036

`A051430(sqrt(A000290(n)))+A051430(n)`
-/

namespace A029661.P8152516967213877036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051430 (SequenceMachineLib.roundAway (Real.sqrt (A000290 n : ℝ))).toNat + A051430 n

end

end A029661.P8152516967213877036

namespace A029661

/-- `A051430(sqrt(A000290(n)))+A051430(n)` -/
def P8152516967213877036.Spec : Prop :=
  ∀ n, P8152516967213877036.a n = A029661 n

end A029661

/-! ## A029661.P801154378815012675

`A051430(A005843(n)/2)+A051430(n)`
-/

namespace A029661.P801154378815012675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051430 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A051430 n

end

end A029661.P801154378815012675

namespace A029661

/-- `A051430(A005843(n)/2)+A051430(n)` -/
def P801154378815012675.Spec : Prop :=
  ∀ n, P801154378815012675.a n = A029661 n

end A029661

/-! ## A029661.P3259439212966442439

`A051430(A005843(n)-n)+A051430(n)`
-/

namespace A029661.P3259439212966442439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051430 (A005843 n - (n : ℤ)).toNat + A051430 n

end

end A029661.P3259439212966442439

namespace A029661

/-- `A051430(A005843(n)-n)+A051430(n)` -/
def P3259439212966442439.Spec : Prop :=
  ∀ n, P3259439212966442439.a n = A029661 n

end A029661

/-! ## A029661.P7769661195874489370

`filter[A029666(A183569(n+1)), (-1)^#]`
-/

namespace A029661.P7769661195874489370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029666 (A183569 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1 : ℚ) ^ (f1 j : ℤ) = 1) n)

end

end A029661.P7769661195874489370

namespace A029661

/-- `filter[A029666(A183569(n+1)), (-1)^#]` -/
def P7769661195874489370.Spec : Prop :=
  ∀ n, P7769661195874489370.a n = A029661 n

end A029661

/-!
# A029662: Numbers to the left of the central numbers of the (2,1)-Pascal triangle A029653.

The programs for A029662, the canonical program `A029662.P6655327354340354651` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029662 has offset 0).

The definition of A029662 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029662.P6655327354340354651

`A029644(n)+A008315(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A029662

/-- `A029644(n)+A008315(n)` -/
def P6655327354340354651.Spec : Prop :=
  ∀ n, P6655327354340354651.a n = A029662 n

theorem P6655327354340354651.correct : P6655327354340354651.Spec := by
  intro n
  simp only [A029662]

end A029662

/-! ## A029662.P9020666855595624617

`A034868(n)+A014462(n+1)`
-/

namespace A029662.P9020666855595624617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034868 n + A014462 (n + 1)

end

end A029662.P9020666855595624617

namespace A029662

/-- `A034868(n)+A014462(n+1)` -/
def P9020666855595624617.Spec : Prop :=
  ∀ n, P9020666855595624617.a n = A029662 n

/-- Found by the tactic `unfold_references`. -/
theorem P9020666855595624617.correct : P9020666855595624617.Spec := by
  intro n
  simp only [A029662, Nat.add_sub_cancel, A029662.P9020666855595624617.a, A029662.P6655327354340354651.a, A008315, A008315.P15103667333557069867.a, A014462, A014462.P14691259310245244798.a, A029644, A029644.P14451125049666601969.a, A034868, A034868.P12965043593595847904.a, A000267, A000267.P8737011026442136894.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029662

/-! ## A029662.P9497864144620515437

`A029628(n)-A014462(n+1)`
-/

namespace A029662.P9497864144620515437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029628 n - A014462 (n + 1)

end

end A029662.P9497864144620515437

namespace A029662

/-- `A029628(n)-A014462(n+1)` -/
def P9497864144620515437.Spec : Prop :=
  ∀ n, P9497864144620515437.a n = A029662 n

/-- Found by the tactic `unfold_references`. -/
theorem P9497864144620515437.correct : P9497864144620515437.Spec := by
  intro n
  simp only [A029662, Nat.add_sub_cancel, A029662.P9497864144620515437.a, A029662.P6655327354340354651.a, A008315, A008315.P15103667333557069867.a, A014462, A014462.P14691259310245244798.a, A029628, A029628.P6623095559692305680.a, A029644, A029644.P14451125049666601969.a, A000267, A000267.P8737011026442136894.a, A034868, A034868.P12965043593595847904.a, A055087, A055087.P7292023998189211287.a, A055086, A055086.P18168198331367643999.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029662

/-! ## A029662.P17703602540735861542

`3*A034868(n)-A008315(n)`
-/

namespace A029662.P17703602540735861542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A034868 n - A008315 n

end

end A029662.P17703602540735861542

namespace A029662

/-- `3*A034868(n)-A008315(n)` -/
def P17703602540735861542.Spec : Prop :=
  ∀ n, P17703602540735861542.a n = A029662 n

/-- Found by the tactic `unfold_references`. -/
theorem P17703602540735861542.correct : P17703602540735861542.Spec := by
  intro n
  simp only [A029662, Nat.add_sub_cancel, A029662.P17703602540735861542.a, A029662.P6655327354340354651.a, A008315, A008315.P15103667333557069867.a, A029644, A029644.P14451125049666601969.a, A034868, A034868.P12965043593595847904.a, A014462, A014462.P14691259310245244798.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, A000267, A000267.P8737011026442136894.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029662

/-! ## A029662.P15445042301794848954

`A034868(A000037(n+1)-1)+A034868(n)`
-/

namespace A029662.P15445042301794848954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034868 (A000037 (n + 1) - 1).toNat + A034868 n

end

end A029662.P15445042301794848954

namespace A029662

/-- `A034868(A000037(n+1)-1)+A034868(n)` -/
def P15445042301794848954.Spec : Prop :=
  ∀ n, P15445042301794848954.a n = A029662 n

end A029662

/-! ## A029662.P15223067390690721723

`A029653(eq[0, A026729(n)])`
-/

namespace A029662.P15223067390690721723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029662.P15223067390690721723

namespace A029662

/-- `A029653(eq[0, A026729(n)])` -/
def P15223067390690721723.Spec : Prop :=
  ∀ n, P15223067390690721723.a n = A029662 n

end A029662

/-! ## A029662.P14534355512954544029

`A029656(A274427(n+1))`
-/

namespace A029662.P14534355512954544029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (A274427 (n + 1)).toNat

end

end A029662.P14534355512954544029

namespace A029662

/-- `A029656(A274427(n+1))` -/
def P14534355512954544029.Spec : Prop :=
  ∀ n, P14534355512954544029.a n = A029662 n

end A029662

/-!
# A029663: Numbers to the right of the central elements of the (2,1)-Pascal triangle A029653 that are different from 1.

The programs for A029663, the canonical program `A029663.P14112828887232245740` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029663 has offset 0).

The definition of A029663 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029663.P14112828887232245740

`A029633(n)-A014411(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A029663

/-- `A029633(n)-A014411(n+1)` -/
def P14112828887232245740.Spec : Prop :=
  ∀ n, P14112828887232245740.a n = A029663 n

theorem P14112828887232245740.correct : P14112828887232245740.Spec := by
  intro n
  simp only [A029663]

end A029663

/-! ## A029663.P2762892361423175233

`A029666(A183569(n+1))`
-/

namespace A029663.P2762892361423175233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029666 (A183569 (n + 1)).toNat

end

end A029663.P2762892361423175233

namespace A029663

/-- `A029666(A183569(n+1))` -/
def P2762892361423175233.Spec : Prop :=
  ∀ n, P2762892361423175233.a n = A029663 n

end A029663

/-! ## A029663.P8977640764255065404

`A110813(eq[0, A026794(1+n)])`
-/

namespace A029663.P8977640764255065404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026794 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029663.P8977640764255065404

namespace A029663

/-- `A110813(eq[0, A026794(1+n)])` -/
def P8977640764255065404.Spec : Prop :=
  ∀ n, P8977640764255065404.a n = A029663 n

end A029663

/-! ## A029663.P2260405879648813635

`A029653(eq[A061896(n), A103452(n)])`
-/

namespace A029663.P2260405879648813635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029663.P2260405879648813635

namespace A029663

/-- `A029653(eq[A061896(n), A103452(n)])` -/
def P2260405879648813635.Spec : Prop :=
  ∀ n, P2260405879648813635.a n = A029663 n

end A029663

/-! ## A029663.P15437741398004601182

`A125165(A274428(n+1)-2)`
-/

namespace A029663.P15437741398004601182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125165 (A274428 (n + 1) - 2).toNat

end

end A029663.P15437741398004601182

namespace A029663

/-- `A125165(A274428(n+1)-2)` -/
def P15437741398004601182.Spec : Prop :=
  ∀ n, P15437741398004601182.a n = A029663 n

end A029663

/-! ## A029663.P4154188323053242161

`A208510(lt[4, A388146(n)])`
-/

namespace A029663.P4154188323053242161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388146 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029663.P4154188323053242161

namespace A029663

/-- `A208510(lt[4, A388146(n)])` -/
def P4154188323053242161.Spec : Prop :=
  ∀ n, P4154188323053242161.a n = A029663 n

end A029663

/-!
# A029664: Odd numbers to the left of the central elements of the (2,1)-Pascal triangle A029653.

The programs for A029664, the canonical program `A029664.P8303718336109731663` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029664 has offset 0).

The definition of A029664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1853 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029664.P8303718336109731663

`A029662(eq[1, A029662(n)%2])`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029664

/-- `A029662(eq[1, A029662(n)%2])` -/
def P8303718336109731663.Spec : Prop :=
  ∀ n, P8303718336109731663.a n = A029664 n

theorem P8303718336109731663.correct : P8303718336109731663.Spec := by
  intro n
  simp only [A029664]

end A029664

/-! ## A029664.P14071188961886835252

`A110813(eq[A004198(n), A030528(n+1)])`
-/

namespace A029664.P14071188961886835252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004198 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029664.P14071188961886835252

namespace A029664

/-- `A110813(eq[A004198(n), A030528(n+1)])` -/
def P14071188961886835252.Spec : Prop :=
  ∀ n, P14071188961886835252.a n = A029664 n

end A029664

/-! ## A029664.P6598857164244063402

`filter[A029662(n), A000035(#)]`
-/

namespace A029664.P6598857164244063402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029664.P6598857164244063402

namespace A029664

/-- `filter[A029662(n), A000035(#)]` -/
def P6598857164244063402.Spec : Prop :=
  ∀ n, P6598857164244063402.a n = A029664 n

end A029664

/-! ## A029664.P1512108344446385530

`filter[A029667(n), A000035(#)]`
-/

namespace A029664.P1512108344446385530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029667 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029664.P1512108344446385530

namespace A029664

/-- `filter[A029667(n), A000035(#)]` -/
def P1512108344446385530.Spec : Prop :=
  ∀ n, P1512108344446385530.a n = A029664 n

end A029664

/-! ## A029664.P17832846151527427521

`filter[A029662(n), A266070(#)]`
-/

namespace A029664.P17832846151527427521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029664.P17832846151527427521

namespace A029664

/-- `filter[A029662(n), A266070(#)]` -/
def P17832846151527427521.Spec : Prop :=
  ∀ n, P17832846151527427521.a n = A029664 n

end A029664

/-!
# A029665: Even numbers to the left of the central elements of the (2,1)-Pascal triangle A029653.

The programs for A029665, there is no canonical definition to state claims against.
-/

/-! ## A029665.P589852021129748476

`2*A051425(n)`
-/

namespace A029665.P589852021129748476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051425 n

end

end A029665.P589852021129748476

/-! ## A029665.P6504649106470476011

`2/root(A051425(n), A260196(n))`
-/

namespace A029665.P6504649106470476011
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 / (A051425 n : ℝ) ^ (1 / (A260196 n : ℝ))

end

end A029665.P6504649106470476011

/-! ## A029665.P12978911759879219265

`A051425(char[1]+n)+A051425(n)`
-/

namespace A029665.P12978911759879219265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051425 ((if ∃ j, f1 j = n then 1 else 0) + n) + A051425 n

end

end A029665.P12978911759879219265

/-! ## A029665.P17639703653831888400

`A051425(n)+gcd(A020761(n), A051425(n))`
-/

namespace A029665.P17639703653831888400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051425 n + (Int.gcd (A020761 n) (A051425 n) : ℤ)

end

end A029665.P17639703653831888400

/-! ## A029665.P15718148639977272770

`A051425(n)+A051425(n)%A005109(n+1)`
-/

namespace A029665.P15718148639977272770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051425 n + Int.tmod (A051425 n) (A005109 (n + 1))

end

end A029665.P15718148639977272770

/-!
# A029666: Numbers to the right of the central elements of the (2,1)-Pascal triangle A029653.

The programs for A029666, the canonical program `A029666.P12567084913895410295` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029666 has offset 0).

The definition of A029666 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029666.P1534853656192062079

`A029648(n)-A008313(n)`
-/

namespace A029666.P1534853656192062079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029648 n - A008313 n

end

end A029666.P1534853656192062079

namespace A029666

/-- `A029648(n)-A008313(n)` -/
def P1534853656192062079.Spec : Prop :=
  ∀ n, P1534853656192062079.a n = A029666 n

/-- Found by the tactic `unfold_references`. -/
theorem P1534853656192062079.correct : P1534853656192062079.Spec := by
  intro n
  simp only [A029666, Nat.add_sub_cancel, A029666.P1534853656192062079.a, A029666.P12567084913895410295.a, A008313, A008313.P7466062722273303324.a, A014413, A014413.P15091523655481802005.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A029648, A029648.P5252646046348079995.a, A008311, A008311.P16507071146551103518.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A000267, A000267.P8737011026442136894.a, A008314, A008314.P17030209366717782596.a, A028391, A028391.P17198271841435315725.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A082375, A082375.P11690082017939293058.a, A161680, A161680.P17206074215489759881.a, A206735, A206735.P15606171917528502899.a, A322832, A322832.P4257575422464920388.a, A000034, A000034.P10773112074177680709.a, A007318, A007318.P11755526479805562006.a, A034868, A034868.P12965043593595847904.a, A070824, A070824.P8619364737303502474.f1, A070824.P8619364737303502474.a, A073424, A073424.P15285082429945185433.a, A122197, A122197.P4223396972267691169.a, A199474, A199474.P17289938978720021697.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A029666

/-! ## A029666.P17706767756267996989

`A028330(n)-A034869(n)`
-/

namespace A029666.P17706767756267996989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028330 n - A034869 n

end

end A029666.P17706767756267996989

namespace A029666

/-- `A028330(n)-A034869(n)` -/
def P17706767756267996989.Spec : Prop :=
  ∀ n, P17706767756267996989.a n = A029666 n

/-- Found by the tactic `unfold_references`. -/
theorem P17706767756267996989.correct : P17706767756267996989.Spec := by
  intro n
  simp only [A029666, Nat.add_sub_cancel, A029666.P17706767756267996989.a, A029666.P12567084913895410295.a, A014413, A014413.P15091523655481802005.a, A028330, A028330.P6625420377303343371.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A034869, A034869.P2608600676671799699.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A000267, A000267.P8737011026442136894.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A161680, A161680.P17206074215489759881.a, A206735, A206735.P15606171917528502899.a, A322832, A322832.P4257575422464920388.a, A007318, A007318.P11755526479805562006.a, A073424, A073424.P15285082429945185433.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029666

/-! ## A029666.P12567084913895410295

`A029632(n)-A014413(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A029666

/-- `A029632(n)-A014413(n+1)` -/
def P12567084913895410295.Spec : Prop :=
  ∀ n, P12567084913895410295.a n = A029666 n

theorem P12567084913895410295.correct : P12567084913895410295.Spec := by
  intro n
  simp only [A029666]

end A029666

/-! ## A029666.P3993043598982243819

`2*A028330(n)-A029614(n)`
-/

namespace A029666.P3993043598982243819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028330 n - A029614 n

end

end A029666.P3993043598982243819

namespace A029666

/-- `2*A028330(n)-A029614(n)` -/
def P3993043598982243819.Spec : Prop :=
  ∀ n, P3993043598982243819.a n = A029666 n

end A029666

/-! ## A029666.P4112901055922965170

`A029614(n)-2*A034869(n)`
-/

namespace A029666.P4112901055922965170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029614 n - 2 * A034869 n

end

end A029666.P4112901055922965170

namespace A029666

/-- `A029614(n)-2*A034869(n)` -/
def P4112901055922965170.Spec : Prop :=
  ∀ n, P4112901055922965170.a n = A029666 n

end A029666

/-! ## A029666.P8697434442728590513

`2*A014413(n+1)-A034869(n)`
-/

namespace A029666.P8697434442728590513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014413 (n + 1) - A034869 n

end

end A029666.P8697434442728590513

namespace A029666

/-- `2*A014413(n+1)-A034869(n)` -/
def P8697434442728590513.Spec : Prop :=
  ∀ n, P8697434442728590513.a n = A029666 n

/-- Found by the tactic `unfold_references`. -/
theorem P8697434442728590513.correct : P8697434442728590513.Spec := by
  intro n
  simp only [A029666, Nat.add_sub_cancel, A029666.P8697434442728590513.a, A029666.P12567084913895410295.a, A014413, A014413.P15091523655481802005.a, A029632, A029632.P1805722220011820677.f1, A029632.P1805722220011820677.f2, A029632.P1805722220011820677.a, A034869, A034869.P2608600676671799699.a, A028330, A028330.P6625420377303343371.a, A029620, A029620.P15826279049411047125.f2, A029620.P15826279049411047125.f1, A029620.P15826279049411047125.a, A029621, A029621.P3765941121051379767.a, A091995, A091995.P16558306300262697301.a, A178300, A178300.P4009562931251449977.a, A000267, A000267.P8737011026442136894.a, A029618, A029618.P10489059941068420010.a, A029655, A029655.P14912270738703485013.a, A161680, A161680.P17206074215489759881.a, A206735, A206735.P15606171917528502899.a, A322832, A322832.P4257575422464920388.a, A007318, A007318.P11755526479805562006.a, A073424, A073424.P15285082429945185433.a, A325191, A325191.P1948114789834443761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A029666

/-! ## A029666.P7829824581255907771

`A110813(lt[0, A207543(n)])`
-/

namespace A029666.P7829824581255907771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029666.P7829824581255907771

namespace A029666

/-- `A110813(lt[0, A207543(n)])` -/
def P7829824581255907771.Spec : Prop :=
  ∀ n, P7829824581255907771.a n = A029666 n

end A029666

/-! ## A029666.P3138704958536546911

`A208510(eq[0, T(n-2,k-1)+T(n-1,k)]+1)` with `a(0)=1`
-/

namespace A029666.P3138704958536546911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp2Left f2 n + SequenceMachineLib.triUp f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A029666.P3138704958536546911

namespace A029666

/-- `A208510(eq[0, T(n-2,k-1)+T(n-1,k)]+1)` -/
def P3138704958536546911.Spec : Prop :=
  ∀ n, P3138704958536546911.a n = A029666 n

end A029666

/-! ## A029666.P15797074887462209806

`A029653(eq[0, A052553(n)])`
-/

namespace A029666.P15797074887462209806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029666.P15797074887462209806

namespace A029666

/-- `A029653(eq[0, A052553(n)])` -/
def P15797074887462209806.Spec : Prop :=
  ∀ n, P15797074887462209806.a n = A029666 n

end A029666

/-! ## A029666.P11530354394949905666

`A029653(comp[A245300(n)])`
-/

namespace A029666.P11530354394949905666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245300 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A029666.P11530354394949905666

namespace A029666

/-- `A029653(comp[A245300(n)])` -/
def P11530354394949905666.Spec : Prop :=
  ∀ n, P11530354394949905666.a n = A029666 n

end A029666

/-!
# A029667: Numbers to the left of the central elements of the (2,1)-Pascal triangle A029653 that are different from 2.

The programs for A029667, the canonical program `A029667.P12356662964523118376` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029667 has offset 0).

The definition of A029667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029667.P12356662964523118376

`A029629(n)-A014463(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029667

/-- `A029629(n)-A014463(n+1)` -/
def P12356662964523118376.Spec : Prop :=
  ∀ n, P12356662964523118376.a n = A029667 n

theorem P12356662964523118376.correct : P12356662964523118376.Spec := by
  intro n
  simp only [A029667]

end A029667

/-! ## A029667.P418516054964842090

`2*A014463(n+1)-A014462(A000037(n+1))`
-/

namespace A029667.P418516054964842090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014463 (n + 1) - A014462 (A000037 (n + 1)).toNat

end

end A029667.P418516054964842090

namespace A029667

/-- `2*A014463(n+1)-A014462(A000037(n+1))` -/
def P418516054964842090.Spec : Prop :=
  ∀ n, P418516054964842090.a n = A029667 n

end A029667

/-! ## A029667.P13062882527326417867

`A029662(A049068(1+n))`
-/

namespace A029667.P13062882527326417867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029662 (A049068 (1 + n)).toNat

end

end A029667.P13062882527326417867

namespace A029667

/-- `A029662(A049068(1+n))` -/
def P13062882527326417867.Spec : Prop :=
  ∀ n, P13062882527326417867.a n = A029667 n

end A029667

/-! ## A029667.P893895279643898303

`A110813(eq[0, A030528(n+1)])`
-/

namespace A029667.P893895279643898303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029667.P893895279643898303

namespace A029667

/-- `A110813(eq[0, A030528(n+1)])` -/
def P893895279643898303.Spec : Prop :=
  ∀ n, P893895279643898303.a n = A029667 n

end A029667

/-! ## A029667.P13047999002009191566

`A029656(eq[0, A030528(n+1)]+2)`
-/

namespace A029667.P13047999002009191566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A029667.P13047999002009191566

namespace A029667

/-- `A029656(eq[0, A030528(n+1)]+2)` -/
def P13047999002009191566.Spec : Prop :=
  ∀ n, P13047999002009191566.a n = A029667 n

end A029667

/-! ## A029667.P16697813670445544658

`A208510(lt[1, T(n-1,k)+T(n-2,k-1)]+1)` with `a(0)=1`
-/

namespace A029667.P16697813670445544658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUp2Left f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A029667.P16697813670445544658

namespace A029667

/-- `A208510(lt[1, T(n-1,k)+T(n-2,k-1)]+1)` -/
def P16697813670445544658.Spec : Prop :=
  ∀ n, P16697813670445544658.a n = A029667 n

end A029667

/-! ## A029667.P14017804152556092305

`A029653(eq[0, A100218(n)])`
-/

namespace A029667.P14017804152556092305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029667.P14017804152556092305

namespace A029667

/-- `A029653(eq[0, A100218(n)])` -/
def P14017804152556092305.Spec : Prop :=
  ∀ n, P14017804152556092305.a n = A029667 n

end A029667

/-! ## A029667.P9446765589137714564

`A110813(eq[0, A104556(n)])`
-/

namespace A029667.P9446765589137714564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104556 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029667.P9446765589137714564

namespace A029667

/-- `A110813(eq[0, A104556(n)])` -/
def P9446765589137714564.Spec : Prop :=
  ∀ n, P9446765589137714564.a n = A029667 n

end A029667

/-!
# A029668: Odd numbers to the right of the central elements of the (2,1)-Pascal triangle A029653 that are different from 1.

The programs for A029668, the canonical program `A029668.P4792847328152490897` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029668 has offset 0).

The definition of A029668 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4535 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029668.P4792847328152490897

`A029657(lt[A029624(n+1), A029624(n)])`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029668

/-- `A029657(lt[A029624(n+1), A029624(n)])` -/
def P4792847328152490897.Spec : Prop :=
  ∀ n, P4792847328152490897.a n = A029668 n

theorem P4792847328152490897.correct : P4792847328152490897.Spec := by
  intro n
  simp only [A029668]

end A029668

/-! ## A029668.P8139379478563972017

`filter[A029663(n), A374134(#)]`
-/

namespace A029668.P8139379478563972017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029663 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A029668.P8139379478563972017

namespace A029668

/-- `filter[A029663(n), A374134(#)]` -/
def P8139379478563972017.Spec : Prop :=
  ∀ n, P8139379478563972017.a n = A029668 n

end A029668

/-! ## A029668.P2474545836808480890

`A029663(eq[1, A040001(A029663(n))])`
-/

namespace A029668.P2474545836808480890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A029663 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029663 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029668.P2474545836808480890

namespace A029668

/-- `A029663(eq[1, A040001(A029663(n))])` -/
def P2474545836808480890.Spec : Prop :=
  ∀ n, P2474545836808480890.a n = A029668 n

end A029668

/-! ## A029668.P17669864914248165769

`filter[A029663(n), A000035(#)]`
-/

namespace A029668.P17669864914248165769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029663 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029668.P17669864914248165769

namespace A029668

/-- `filter[A029663(n), A000035(#)]` -/
def P17669864914248165769.Spec : Prop :=
  ∀ n, P17669864914248165769.a n = A029668 n

end A029668

/-! ## A029668.P420355038277162122

`filter[A029663(n), A266070(#)]`
-/

namespace A029668.P420355038277162122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029663 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A029668.P420355038277162122

namespace A029668

/-- `filter[A029663(n), A266070(#)]` -/
def P420355038277162122.Spec : Prop :=
  ∀ n, P420355038277162122.a n = A029668 n

end A029668

/-!
# A029669: Odd numbers in the (2,1)-Pascal triangle A029653.

The programs for A029669, the canonical program `A029669.P68774104379544405` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029669 has offset 0).

The definition of A029669 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8348 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029669.P68774104379544405

`filter[T(n-1,k)+T(n-1,k-1), #%2]` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029669

/-- `filter[T(n-1,k)+T(n-1,k-1), #%2]` -/
def P68774104379544405.Spec : Prop :=
  ∀ n, (P68774104379544405.a n : ℤ) = A029669 n

theorem P68774104379544405.correct : P68774104379544405.Spec := by
  intro n
  simp only [A029669]

end A029669

/-! ## A029669.P12114681955380181384

`A029655(eq[1, A029655(n)%2])`
-/

namespace A029669.P12114681955380181384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029655 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029669.P12114681955380181384

namespace A029669

/-- `A029655(eq[1, A029655(n)%2])` -/
def P12114681955380181384.Spec : Prop :=
  ∀ n, P12114681955380181384.a n = A029669 n

end A029669

/-! ## A029669.P9748670062957588084

`filter[A029653(n), gcd(2, #)]`
-/

namespace A029669.P9748670062957588084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 2 (f1 j) = 1) n)

end

end A029669.P9748670062957588084

namespace A029669

/-- `filter[A029653(n), gcd(2, #)]` -/
def P9748670062957588084.Spec : Prop :=
  ∀ n, P9748670062957588084.a n = A029669 n

end A029669

/-! ## A029669.P3711216783419815184

`A029653(eq[1, A029653(n)%2])`
-/

namespace A029669.P3711216783419815184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029653 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029669.P3711216783419815184

namespace A029669

/-- `A029653(eq[1, A029653(n)%2])` -/
def P3711216783419815184.Spec : Prop :=
  ∀ n, P3711216783419815184.a n = A029669 n

end A029669

/-! ## A029669.P9131568129684147017

`filter[A029653(n), A276086((-1)^#+1)]`
-/

namespace A029669.P9131568129684147017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276086 (SequenceMachineLib.roundAway ((-1 : ℚ) ^ (f1 j : ℤ) + 1)).toNat = 1) n)

end

end A029669.P9131568129684147017

namespace A029669

/-- `filter[A029653(n), A276086((-1)^#+1)]` -/
def P9131568129684147017.Spec : Prop :=
  ∀ n, P9131568129684147017.a n = A029669 n

end A029669

/-! ## A029669.P12566939568918320871

`A208510(eq[1, (A097805(n+1)+A007318(n))%2]+1)`
-/

namespace A029669.P12566939568918320871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097805 (n + 1) + A007318 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A029669.P12566939568918320871

namespace A029669

/-- `A208510(eq[1, (A097805(n+1)+A007318(n))%2]+1)` -/
def P12566939568918320871.Spec : Prop :=
  ∀ n, P12566939568918320871.a n = A029669 n

end A029669

/-! ## A029669.P14041488489349054100

`filter[A029653(n), A000035(#)]`
-/

namespace A029669.P14041488489349054100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029669.P14041488489349054100

namespace A029669

/-- `filter[A029653(n), A000035(#)]` -/
def P14041488489349054100.Spec : Prop :=
  ∀ n, P14041488489349054100.a n = A029669 n

end A029669

/-! ## A029669.P4517492354797717803

`filter[A029655(n), A000035(#)]`
-/

namespace A029669.P4517492354797717803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029669.P4517492354797717803

namespace A029669

/-- `filter[A029655(n), A000035(#)]` -/
def P4517492354797717803.Spec : Prop :=
  ∀ n, P4517492354797717803.a n = A029669 n

end A029669

/-! ## A029669.P1868117792454369628

`filter[A131084(n+3), A000035(#)]`
-/

namespace A029669.P1868117792454369628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131084 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A029669.P1868117792454369628

namespace A029669

/-- `filter[A131084(n+3), A000035(#)]` -/
def P1868117792454369628.Spec : Prop :=
  ∀ n, P1868117792454369628.a n = A029669 n

end A029669

/-!
# A029671: Theta series of quadratic form with Gram matrix [ 2, 1, 0; 1, 4, 1; 0, 1, 4 ].

The programs for A029671, there is no canonical definition to state claims against.
-/

/-! ## A029671.P2033382362757644780

`(A029670(4*n)+A029670(n))/2`
-/

namespace A029671.P2033382362757644780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029670 (4 * n) + A029670 n : ℚ) / 2

end

end A029671.P2033382362757644780

/-! ## A029671.P3932514249451456220

`A004525(A029670(4*n)+A029670(n))`
-/

namespace A029671.P3932514249451456220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A029670 (4 * n) + A029670 n).toNat

end

end A029671.P3932514249451456220

/-! ## A029671.P169497356417674944

`A004526(A029670(4*n)+A029670(n))`
-/

namespace A029671.P169497356417674944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A029670 (4 * n) + A029670 n).toNat

end

end A029671.P169497356417674944

/-! ## A029671.P1722360332671034396

`A057979(A029670(4*n)+A029670(n)+1)`
-/

namespace A029671.P1722360332671034396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A029670 (4 * n) + A029670 n + 1).toNat

end

end A029671.P1722360332671034396

/-! ## A029671.P9831308782096361715

`A008619(A029670(4*n)+A029670(n))-1`
-/

namespace A029671.P9831308782096361715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A029670 (4 * n) + A029670 n).toNat - 1

end

end A029671.P9831308782096361715

/-! ## A029671.P6655356237883725479

`A080513(A029670(4*n)+A029670(n))-1`
-/

namespace A029671.P6655356237883725479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A029670 (4 * n) + A029670 n).toNat - 1

end

end A029671.P6655356237883725479

/-!
# A029673: Theta series of quadratic form with Gram matrix [ 2, 0, 1; 0, 4, 2; 1, 2, 4 ].

The programs for A029673, there is no canonical definition to state claims against.
-/

/-! ## A029673.P4117276378073804954

`A029595(2*n)`
-/

namespace A029673.P4117276378073804954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029595 (2 * n)

end

end A029673.P4117276378073804954

/-! ## A029673.P8122820568406816485

`A029595(A004277(n))-C(2, n+2)`
-/

namespace A029673.P8122820568406816485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029595 (A004277 n).toNat - (Nat.choose 2 (n + 2) : ℤ)

end

end A029673.P8122820568406816485

/-! ## A029673.P15790505760568647198

`A029595(A004277(n))-A000007(n)`
-/

namespace A029673.P15790505760568647198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029595 (A004277 n).toNat - A000007 n

end

end A029673.P15790505760568647198

/-! ## A029673.P18245937287035616690

`A029595(A004277(n))/A054977(n)`
-/

namespace A029673.P18245937287035616690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029595 (A004277 n).toNat : ℚ) / (A054977 n : ℚ)

end

end A029673.P18245937287035616690

/-! ## A029673.P761915276294275360

`A118759(A029595(record[A294317(n)]))`
-/

namespace A029673.P761915276294275360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294317 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A029595 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A029673.P761915276294275360

/-!
# A029674: Numbers represented by quadratic form with Gram matrix [ 3, 1, 0; 1, 3, 1; 0, 1, 4 ].

The programs for A029674, there is no canonical definition to state claims against.
-/

/-! ## A029674.P9839280591640339487

`lt[0, A029676(n)]`
-/

namespace A029674.P9839280591640339487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029676 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029674.P9839280591640339487

/-! ## A029674.P17555362118247936106

`eq[1, A157928(A029676(n)+1)]`
-/

namespace A029674.P17555362118247936106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 (A029676 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029674.P17555362118247936106

/-! ## A029674.P14995561778561663932

`eq[1, A157928(2*A029676(n))]`
-/

namespace A029674.P14995561778561663932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 (2 * A029676 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029674.P14995561778561663932

/-! ## A029674.P9414582382395474353

`eq[A057427(n), A157928(A029676(n))]`
-/

namespace A029674.P9414582382395474353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 (A029676 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029674.P9414582382395474353

/-! ## A029674.P14180985328498804146

`eq[0, A000038(A029676(n)²)]`
-/

namespace A029674.P14180985328498804146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A029676 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029674.P14180985328498804146

/-! ## A029674.P5151043428860521133

`eq[0, A029681(A029676(n)²)]`
-/

namespace A029674.P5151043428860521133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029681 (A029676 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029674.P5151043428860521133

/-! ## A029674.P13304857189049237621

`eq[2, A000122(A029676(n)²)]`
-/

namespace A029674.P13304857189049237621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A029676 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029674.P13304857189049237621

/-!
# A029675: Numbers represented by quadratic form with Gram matrix [ 3, 1, -1; 1, 4, 1; -1, 1, 3 ].

The programs for A029675, there is no canonical definition to state claims against.
-/

/-! ## A029675.P9547768391488350698

`lt[2, A029678(n)+2]`
-/

namespace A029675.P9547768391488350698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029678 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029675.P9547768391488350698

/-! ## A029675.P17444997216925291691

`eq[0, A000007(A029678(n))]`
-/

namespace A029675.P17444997216925291691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A029678 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029675.P17444997216925291691

/-! ## A029675.P5976209985202072677

`eq[1, A057427(2*A029678(n))]`
-/

namespace A029675.P5976209985202072677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (2 * A029678 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029675.P5976209985202072677

/-! ## A029675.P14483922529406552912

`lt[2, A029678(n)*A040801(n)]`
-/

namespace A029675.P14483922529406552912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029678 n * A040801 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029675.P14483922529406552912

/-! ## A029675.P1525898054062249003

`lt[A008587(n)%2, A029678(n)]`
-/

namespace A029675.P1525898054062249003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008587 n) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029678 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A029675.P1525898054062249003

/-! ## A029675.P9169236147625807262

`lt[A283442(n)%2, A029678(n)]`
-/

namespace A029675.P9169236147625807262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A283442 n) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029678 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A029675.P9169236147625807262

/-! ## A029675.P6179633387469720816

`eq[1, gcd(A029678(n), A054801(n+1))]`
-/

namespace A029675.P6179633387469720816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029678 n) (A054801 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029675.P6179633387469720816

/-! ## A029675.P4906767994325911142

`eq[A260196(n)², A054977(A029678(n))]`
-/

namespace A029675.P4906767994325911142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (A029678 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029675.P4906767994325911142

/-! ## A029675.P3749632248062786818

`eq[A159075(n)+1, A054977(A029678(n))]`
-/

namespace A029675.P3749632248062786818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (A029678 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029675.P3749632248062786818

/-! ## A029675.P10654800340570862769

`eq[A260196(n+1), A260196(A029678(n))]`
-/

namespace A029675.P10654800340570862769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 (A029678 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029675.P10654800340570862769

/-! ## A029675.P4193563621436247404

`eq[0, A029681(A029678(n)²)]`
-/

namespace A029675.P4193563621436247404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029681 (A029678 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029675.P4193563621436247404

/-! ## A029675.P5161771831913916527

`eq[1, A057427(A029678(n)²)]`
-/

namespace A029675.P5161771831913916527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A029678 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029675.P5161771831913916527

/-! ## A029675.P1209588772729048799

`eq[2, A000122(A029678(n)²)]`
-/

namespace A029675.P1209588772729048799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A029678 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029675.P1209588772729048799

/-! ## A029675.P376053662599030942

`eq[A260196(n*A029678(n)), A260196(n)]`
-/

namespace A029675.P376053662599030942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 ((n : ℤ) * A029678 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029675.P376053662599030942

/-!
# A029678: Theta series of quadratic form with Gram matrix [ 3, 1, -1; 1, 4, 1; -1, 1, 3 ].

The programs for A029678, there is no canonical definition to state claims against.
-/

/-! ## A029678.P4542000911270630395

`and(A086389(A167499(n)), A133016(n+1))`
-/

namespace A029678.P4542000911270630395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086389 (A167499 n).toNat) (A133016 (n + 1))

end

end A029678.P4542000911270630395

/-! ## A029678.P3972337075141702849

`and(A078099(n+1), A324943(A320305(n)))`
-/

namespace A029678.P3972337075141702849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A078099 (n + 1)) (A324943 (A320305 n).toNat)

end

end A029678.P3972337075141702849

/-! ## A029678.P1242507887755583729

`and(A000005(A264746(n+1)), A164525(n+1))`
-/

namespace A029678.P1242507887755583729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (A264746 (n + 1)).toNat) (A164525 (n + 1))

end

end A029678.P1242507887755583729

/-! ## A029678.P7760555650719663019

`and(A005811(A237671(2*n+3)), A161590(n+3))`
-/

namespace A029678.P7760555650719663019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005811 (A237671 (2 * n + 3)).toNat) (A161590 (n + 3))

end

end A029678.P7760555650719663019

/-!
# A029680: Theta series of quadratic form with Gram matrix [ 4, 2, 2; 2, 4, 1; 2, 1, 6 ].

The programs for A029680, there is no canonical definition to state claims against.
-/

/-! ## A029680.P17780108239199161465

`A320239(2*n)`
-/

namespace A029680.P17780108239199161465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320239 (2 * n)

end

end A029680.P17780108239199161465

/-! ## A029680.P3683829714583415813

`A320239(A004277(n))-A000007(n)`
-/

namespace A029680.P3683829714583415813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320239 (A004277 n).toNat - A000007 n

end

end A029680.P3683829714583415813

/-! ## A029680.P9122021029872421287

`A320239(A004277(n))^A001221(A282795(n+1))`
-/

namespace A029680.P9122021029872421287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A320239 (A004277 n).toNat : ℚ) ^ (A001221 (A282795 (n + 1)).toNat : ℤ)

end

end A029680.P9122021029872421287

/-! ## A029680.P1674064792367612995

`A320239(A004277(n)+A000007(n))+A000007(n)`
-/

namespace A029680.P1674064792367612995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320239 (A004277 n + A000007 n).toNat + A000007 n

end

end A029680.P1674064792367612995

/-!
# A029682: Theta series of quadratic form with Gram matrix [ 2, 1, 0; 1, 2, 1; 0, 1, 4 ].

The programs for A029682, there is no canonical definition to state claims against.
-/

/-! ## A029682.P8397326185913910093

`(A029673(2*n)+A029595(n))/2`
-/

namespace A029682.P8397326185913910093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029673 (2 * n) + A029595 n : ℚ) / 2

end

end A029682.P8397326185913910093

/-! ## A029682.P6984381731483586038

`A001281(A029673(2*n)+A029595(n))`
-/

namespace A029682.P6984381731483586038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A029673 (2 * n) + A029595 n).toNat

end

end A029682.P6984381731483586038

/-! ## A029682.P1331210533817506258

`A004525(A029673(2*n)+A029595(n))`
-/

namespace A029682.P1331210533817506258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A029673 (2 * n) + A029595 n).toNat

end

end A029682.P1331210533817506258

/-! ## A029682.P11006927377469961816

`A014682(A029673(2*n)+A029595(n))`
-/

namespace A029682.P11006927377469961816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A029673 (2 * n) + A029595 n).toNat

end

end A029682.P11006927377469961816

/-! ## A029682.P8218481218968848271

`A064680(A029673(2*n)+A029595(n))`
-/

namespace A029682.P8218481218968848271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 (A029673 (2 * n) + A029595 n).toNat

end

end A029682.P8218481218968848271

/-! ## A029682.P6631359941160842612

`A110654(A029673(2*n)+A029595(n))`
-/

namespace A029682.P6631359941160842612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A029673 (2 * n) + A029595 n).toNat

end

end A029682.P6631359941160842612

/-! ## A029682.P4428942634493590565

`A028971(4*n)`
-/

namespace A029682.P4428942634493590565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028971 (4 * n)

end

end A029682.P4428942634493590565

/-! ## A029682.P13137624626689647278

`A028971(A008574(n))+A008683(A008574(n))`
-/

namespace A029682.P13137624626689647278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028971 (A008574 n).toNat + A008683 (A008574 n).toNat

end

end A029682.P13137624626689647278

/-! ## A029682.P8144592796920124808

`A028973(A283442(4*n))`
-/

namespace A029682.P8144592796920124808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028973 (A283442 (4 * n)).toNat

end

end A029682.P8144592796920124808

/-! ## A029682.P9547750824061982305

`A028973(4*5*n)`
-/

namespace A029682.P9547750824061982305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028973 (4 * (5 * n))

end

end A029682.P9547750824061982305

/-!
# A029684: n-th digit after decimal point of 4th root of n.

The programs for A029684, the canonical program `A029684.P4050177541158673298` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029684 has offset 1).

The definition of A029684 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029684.P4050177541158673298

`floor((n+1)^(1/4)*10^(n+1))%10`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029684

/-- `floor((n+1)^(1/4)*10^(n+1))%10` -/
def P4050177541158673298.Spec : Prop :=
  ∀ n, P4050177541158673298.a n = A029684 (n + 1)

theorem P4050177541158673298.correct : P4050177541158673298.Spec := by
  intro n
  simp only [A029684, Nat.add_sub_cancel]

end A029684

/-!
# A029691: n-th binary digit in fractional part of square root of n.

The programs for A029691, the canonical program `A029691.P5834615664010623992` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029691 has offset 1).

The definition of A029691 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029691.P5834615664010623992

`and(1, floor(sqrt(n+1)*A000079(n+1)))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029691

/-- `and(1, floor(sqrt(n+1)*A000079(n+1)))` -/
def P5834615664010623992.Spec : Prop :=
  ∀ n, P5834615664010623992.a n = A029691 (n + 1)

theorem P5834615664010623992.correct : P5834615664010623992.Spec := by
  intro n
  simp only [A029691, Nat.add_sub_cancel]

end A029691

/-! ## A029691.P11200314337337307032

`floor(2*sqrt((n+1)*4^n))%2`
-/

namespace A029691.P11200314337337307032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt ((n + 1) * 4 ^ n : ℝ)⌋ 2

end

end A029691.P11200314337337307032

namespace A029691

/-- `floor(2*sqrt((n+1)*4^n))%2` -/
def P11200314337337307032.Spec : Prop :=
  ∀ n, P11200314337337307032.a n = A029691 (n + 1)

end A029691

/-! ## A029691.P14766968068668769445

`xor(A051731(A063008(n)), A273511(n+2))`
-/

namespace A029691.P14766968068668769445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051731 (A063008 n).toNat) (A273511 (n + 2))

end

end A029691.P14766968068668769445

namespace A029691

/-- `xor(A051731(A063008(n)), A273511(n+2))` -/
def P14766968068668769445.Spec : Prop :=
  ∀ n, P14766968068668769445.a n = A029691 (n + 1)

end A029691

/-! ## A029691.P10679607936295773783

`A152228(ceil(A099393(n)/2)%A286366(n+1))`
-/

namespace A029691.P10679607936295773783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152228 (Int.tmod ⌈(A099393 n : ℚ) / 2⌉ (A286366 (n + 1))).toNat

end

end A029691.P10679607936295773783

namespace A029691

/-- `A152228(ceil(A099393(n)/2)%A286366(n+1))` -/
def P10679607936295773783.Spec : Prop :=
  ∀ n, P10679607936295773783.a n = A029691 (n + 1)

end A029691

/-! ## A029691.P13106516769490716323

`A095076(A127218(n)*A247812(n+1))`
-/

namespace A029691.P13106516769490716323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095076 (A127218 n * A247812 (n + 1)).toNat

end

end A029691.P13106516769490716323

namespace A029691

/-- `A095076(A127218(n)*A247812(n+1))` -/
def P13106516769490716323.Spec : Prop :=
  ∀ n, P13106516769490716323.a n = A029691 (n + 1)

end A029691

/-!
# A029692: n-th bit in binary expansion of square root of n.

The programs for A029692, there is no canonical definition to state claims against.
-/

/-! ## A029692.P3075118915980615373

`A030190(A019390(n+1)*A064413(n+1))`
-/

namespace A029692.P3075118915980615373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 (A019390 (n + 1) * A064413 (n + 1)).toNat

end

end A029692.P3075118915980615373

/-! ## A029692.P3814882186459144918

`A014707(A131142(2*n)+A088932(2*n+1))`
-/

namespace A029692.P3814882186459144918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (A131142 (2 * n) + A088932 (2 * n + 1)).toNat

end

end A029692.P3814882186459144918

/-! ## A029692.P13334979280284034190

`and(A099837(A108044(6*n+9)), A267708(9*n+4))`
-/

namespace A029692.P13334979280284034190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099837 (A108044 (6 * n + 9)).toNat) (A267708 (9 * n + 4))

end

end A029692.P13334979280284034190

/-! ## A029692.P2778528644155311090

`lt[A342747(n+1), A342735(n+1)]%2`
-/

namespace A029692.P2778528644155311090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342735 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n % 2

end

end A029692.P2778528644155311090

/-! ## A029692.P12964854929824391594

`A085002(A029448(n+1))`
-/

namespace A029692.P12964854929824391594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085002 (A029448 (n + 1)).toNat

end

end A029692.P12964854929824391594

/-!
# A029693: n-th binary digit in fractional part of cube root of n.

The programs for A029693, there is no canonical definition to state claims against.
-/

/-! ## A029693.P12963182279020207002

`A030308(A230275(n+1)+A035506(2*(n+2)))`
-/

namespace A029693.P12963182279020207002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A230275 (n + 1) + A035506 (2 * (n + 2))).toNat

end

end A029693.P12963182279020207002

/-! ## A029693.P6488299541339514585

`A030301(A206916(n)^Δ[A102781(n+1)])`
-/

namespace A029693.P6488299541339514585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030301 (SequenceMachineLib.roundAway ((A206916 n : ℚ) ^ (f1 (n + 1) - f1 n : ℤ))).toNat

end

end A029693.P6488299541339514585

/-! ## A029693.P16220172600058045739

`A010060(∑[∑[A066980(n+4)]+n]+n)`
-/

namespace A029693.P16220172600058045739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066980 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A029693.P16220172600058045739

/-! ## A029693.P9994412001412651155

`A286990(A318371(n+1)+A303002(n+1))`
-/

namespace A029693.P9994412001412651155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286990 (A318371 (n + 1) + A303002 (n + 1)).toNat

end

end A029693.P9994412001412651155

/-! ## A029693.P10513187872233983977

`A059841(A194226(n+1)+A000070(n))`
-/

namespace A029693.P10513187872233983977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A194226 (n + 1) + A000070 n).toNat

end

end A029693.P10513187872233983977

/-!
# A029694: n-th bit in binary expansion of cube root of n.

The programs for A029694, there is no canonical definition to state claims against.
-/

/-! ## A029694.P8478455988089033599

`Δ[A373791(A356194(n+1))]²`
-/

namespace A029694.P8478455988089033599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373791 (A356194 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A029694.P8478455988089033599

/-! ## A029694.P1788050577332673894

`A284848(lcm(A084854(n+1), A315329(n)))`
-/

namespace A029694.P1788050577332673894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284848 (Int.lcm (A084854 (n + 1)) (A315329 n))

end

end A029694.P1788050577332673894

/-! ## A029694.P12901736351332850941

`A288997(A008619(n)*A270296(n+1))`
-/

namespace A029694.P12901736351332850941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288997 (A008619 n * A270296 (n + 1)).toNat

end

end A029694.P12901736351332850941

/-! ## A029694.P8771898654649203322

`A010060(A288249(n+3)+A083346(n+1))`
-/

namespace A029694.P8771898654649203322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A288249 (n + 3) + A083346 (n + 1)).toNat

end

end A029694.P8771898654649203322

/-! ## A029694.P14924668605616091178

`A010054(gcd(A056040(n+2), A151531(n+1)))`
-/

namespace A029694.P14924668605616091178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (Int.gcd (A056040 (n + 2)) (A151531 (n + 1)))

end

end A029694.P14924668605616091178

/-!
# A029697: Number of words of length 2n in the 6 transpositions of S[ 4 ] equivalent to the identity.

The programs for A029697, the canonical program `A029697.P11224692558306356816` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029697 has offset 1).

The definition of A029697 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029697.P2378910614885602722

`ogf((6-120x)/(1-40x+144x^2))`
-/

namespace A029697.P2378910614885602722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -120] [1, -40, 144] n

end

end A029697.P2378910614885602722

namespace A029697

/-- `ogf((6-120x)/(1-40x+144x^2))` -/
def P2378910614885602722.Spec : Prop :=
  ∀ n, P2378910614885602722.a n = A029697 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2378910614885602722.correct : P2378910614885602722.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029697, Nat.add_sub_cancel, A029697.P2378910614885602722.a, A029697.P11224692558306356816.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A029697

/-! ## A029697.P6521131114395353132

`(9*4^(n+1)+36^(n+1))/12`
-/

namespace A029697.P6521131114395353132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * 4 ^ (n + 1) + 36 ^ (n + 1) : ℚ) / 12

end

end A029697.P6521131114395353132

namespace A029697

/-- `(9*4^(n+1)+36^(n+1))/12` -/
def P6521131114395353132.Spec : Prop :=
  ∀ n, P6521131114395353132.a n = (A029697 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6521131114395353132.correct : P6521131114395353132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A029697, Nat.add_sub_cancel, A029697.P6521131114395353132.a, A029697.P11224692558306356816.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A029697, Nat.add_sub_cancel, A029697.P6521131114395353132.a, A029697.P11224692558306356816.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A029697

/-! ## A029697.P11224692558306356816

`40*a(n-1)-144*a(n-2)` with `a(0)=6, a(1)=120`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029697

/-- `40*a(n-1)-144*a(n-2)` -/
def P11224692558306356816.Spec : Prop :=
  ∀ n, P11224692558306356816.a n = A029697 (n + 1)

theorem P11224692558306356816.correct : P11224692558306356816.Spec := by
  intro n
  simp only [A029697, Nat.add_sub_cancel]

end A029697

/-! ## A029697.P15744953069749639424

`3*A074601(2*n)`
-/

namespace A029697.P15744953069749639424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A074601 (2 * n)

end

end A029697.P15744953069749639424

namespace A029697

/-- `3*A074601(2*n)` -/
def P15744953069749639424.Spec : Prop :=
  ∀ n, P15744953069749639424.a n = A029697 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15744953069749639424.correct : P15744953069749639424.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A029697, Nat.add_sub_cancel, A029697.P15744953069749639424.a, A029697.P11224692558306356816.a, A074601, A074601.P15053699154710411113.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A029697, Nat.add_sub_cancel, A029697.P15744953069749639424.a, A029697.P11224692558306356816.a, A074601, A074601.P15053699154710411113.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A029697

/-! ## A029697.P13154567886250777906

`6*A081335(2*n)`
-/

namespace A029697.P13154567886250777906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A081335 (2 * n)

end

end A029697.P13154567886250777906

namespace A029697

/-- `6*A081335(2*n)` -/
def P13154567886250777906.Spec : Prop :=
  ∀ n, P13154567886250777906.a n = A029697 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13154567886250777906.correct : P13154567886250777906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029697] [A029697.P13154567886250777906.a, A029697.P11224692558306356816.a] [A081335, A081335.P912104034244107122.a]

end A029697

/-! ## A029697.P10563436413824549000

`A380996(2*n+1)-1`
-/

namespace A029697.P10563436413824549000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380996 (2 * n + 1) - 1

end

end A029697.P10563436413824549000

namespace A029697

/-- `A380996(2*n+1)-1` -/
def P10563436413824549000.Spec : Prop :=
  ∀ n, P10563436413824549000.a n = A029697 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10563436413824549000.correct : P10563436413824549000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029697] [A029697.P10563436413824549000.a, A029697.P11224692558306356816.a] [A380996, A380996.P16409620632432053402.a]

end A029697

/-! ## A029697.P16241459903166657287

`2*A092803(2*n+1)`
-/

namespace A029697.P16241459903166657287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A092803 (2 * n + 1)

end

end A029697.P16241459903166657287

namespace A029697

/-- `2*A092803(2*n+1)` -/
def P16241459903166657287.Spec : Prop :=
  ∀ n, P16241459903166657287.a n = A029697 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16241459903166657287.correct : P16241459903166657287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029697] [A029697.P16241459903166657287.a, A029697.P11224692558306356816.a] [A092803, A092803.P6459068907648682407.a]

end A029697

/-! ## A029697.P16537471203468254009

`3*A092807(2*n+1)`
-/

namespace A029697.P16537471203468254009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A092807 (2 * n + 1)

end

end A029697.P16537471203468254009

namespace A029697

/-- `3*A092807(2*n+1)` -/
def P16537471203468254009.Spec : Prop :=
  ∀ n, P16537471203468254009.a n = A029697 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16537471203468254009.correct : P16537471203468254009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029697] [A029697.P16537471203468254009.a, A029697.P11224692558306356816.a] [A092807, A092807.P7830710792441340514.a]

end A029697

/-! ## A029697.P10153862576584320841

`lcm(Δ[A002446(n)], A062396(n))`
-/

namespace A029697.P10153862576584320841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002446 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A062396 n)

end

end A029697.P10153862576584320841

namespace A029697

/-- `lcm(Δ[A002446(n)], A062396(n))` -/
def P10153862576584320841.Spec : Prop :=
  ∀ n, (P10153862576584320841.a n : ℤ) = A029697 (n + 1)

end A029697

/-! ## A029697.P14390093730774696849

`A083884(n)*A164908(n+1)`
-/

namespace A029697.P14390093730774696849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083884 n * A164908 (n + 1)

end

end A029697.P14390093730774696849

namespace A029697

/-- `A083884(n)*A164908(n+1)` -/
def P14390093730774696849.Spec : Prop :=
  ∀ n, P14390093730774696849.a n = A029697 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14390093730774696849.correct : P14390093730774696849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029697] [A029697.P14390093730774696849.a, A029697.P11224692558306356816.a] [A083884, A083884.P3536560358876351984.a, A164908, A164908.P12007200972243363222.a]

end A029697

/-!
# A029698: Number of words of length 2n in the 10 transpositions of S[5] equivalent to the identity.

The programs for A029698, the canonical program `A029698.P4288424728995986081` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029698 has offset 1).

The definition of A029698 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029698.P4288424728995986081

`(25*4^(n+1)+16*25^(n+1)+100^(n+1))/60`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029698

/-- `(25*4^(n+1)+16*25^(n+1)+100^(n+1))/60` -/
def P4288424728995986081.Spec : Prop :=
  ∀ n, P4288424728995986081.a n = (A029698 (n + 1) : ℚ)

end A029698

/-!
# A029699: Number of words of length 4 in the n(n-1)/2 transpositions of S[ n ] equivalent to the identity.

The programs for A029699, the canonical program `A029699.P1867875014966050622` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029699 has offset 1).

The definition of A029699 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029699.P17920764793178135202

`ogf((x+22x^2-5x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A029699.P17920764793178135202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 22, -5] [1, -5, 10, -10, 5, -1] n

end

end A029699.P17920764793178135202

namespace A029699

/-- `ogf((x+22x^2-5x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17920764793178135202.Spec : Prop :=
  ∀ n, P17920764793178135202.a n = A029699 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17920764793178135202.correct : P17920764793178135202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029699, Nat.add_sub_cancel, A029699.P17920764793178135202.a, A029699.P1867875014966050622.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A029699

/-! ## A029699.P7917841497478154832

`(n+1)*n*(3*(n+1)²+n+1-12)/4`
-/

namespace A029699.P7917841497478154832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * n : ℤ) * ((3 * (n + 1) ^ 2 + (n + 1) : ℤ) - 12) : ℚ) / 4

end

end A029699.P7917841497478154832

namespace A029699

/-- `(n+1)*n*(3*(n+1)²+n+1-12)/4` -/
def P7917841497478154832.Spec : Prop :=
  ∀ n, P7917841497478154832.a n = (A029699 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7917841497478154832.correct : P7917841497478154832.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A029699, Nat.add_sub_cancel, A029699.P7917841497478154832.a, A029699.P1867875014966050622.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A029699, Nat.add_sub_cancel, A029699.P7917841497478154832.a, A029699.P1867875014966050622.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A029699

/-! ## A029699.P1867875014966050622

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=27, a(3)=120, a(4)=340`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029699

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P1867875014966050622.Spec : Prop :=
  ∀ n, P1867875014966050622.a n = A029699 (n + 1)

theorem P1867875014966050622.correct : P1867875014966050622.Spec := by
  intro n
  simp only [A029699, Nat.add_sub_cancel]

end A029699

/-! ## A029699.P1054220038442291705

`∑[6*(n+2)*C(n, 2)+n]`
-/

namespace A029699.P1054220038442291705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (n + 2) * Nat.choose n 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029699.P1054220038442291705

namespace A029699

/-- `∑[6*(n+2)*C(n, 2)+n]` -/
def P1054220038442291705.Spec : Prop :=
  ∀ n, (P1054220038442291705.a n : ℤ) = A029699 (n + 1)

end A029699

/-! ## A029699.P3335923445845202562

`∑[3+a(n-1)]*∑[n]` with `a(0)=-4, a(1)=5`
-/

namespace A029699.P3335923445845202562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-4, 5] fun n f1 =>
  3 + f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A029699.P3335923445845202562

namespace A029699

/-- `∑[3+a(n-1)]*∑[n]` -/
def P3335923445845202562.Spec : Prop :=
  ∀ n, P3335923445845202562.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3335923445845202562.correct : P3335923445845202562.Spec := by
  sequence_tactic Tactics.keepers_merged [A029699] [A029699.P3335923445845202562.f1, A029699.P3335923445845202562.f2, A029699.P3335923445845202562.a, A029699.P1867875014966050622.a] []

end A029699

/-! ## A029699.P4681135623508201368

`∑[(∑[gcd(6*n, C(n, n²))]-1)*n]`
-/

namespace A029699.P4681135623508201368
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (6 * n) (Nat.choose n (n ^ 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029699.P4681135623508201368

namespace A029699

/-- `∑[(∑[gcd(6*n, C(n, n²))]-1)*n]` -/
def P4681135623508201368.Spec : Prop :=
  ∀ n, P4681135623508201368.a n = A029699 (n + 1)

end A029699

/-! ## A029699.P1383482918732973626

`∑[(A004538(n)-4)*n]`
-/

namespace A029699.P1383482918732973626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004538 n - 4) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029699.P1383482918732973626

namespace A029699

/-- `∑[(A004538(n)-4)*n]` -/
def P1383482918732973626.Spec : Prop :=
  ∀ n, P1383482918732973626.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1383482918732973626.correct : P1383482918732973626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P1383482918732973626.f1, A029699.P1383482918732973626.a, A029699.P1867875014966050622.a] [A004538, A004538.P10298653278695798692.a]

end A029699

/-! ## A029699.P13402188905481411127

`∑[(A003215(n)-6)*n]`
-/

namespace A029699.P13402188905481411127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003215 n - 6) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029699.P13402188905481411127

namespace A029699

/-- `∑[(A003215(n)-6)*n]` -/
def P13402188905481411127.Spec : Prop :=
  ∀ n, P13402188905481411127.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13402188905481411127.correct : P13402188905481411127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P13402188905481411127.f1, A029699.P13402188905481411127.a, A029699.P1867875014966050622.a] [A003215, A003215.P5851317289441473820.a]

end A029699

/-! ## A029699.P9148570196669966921

`∑[A100536(n+1)*(n-1)+1]`
-/

namespace A029699.P9148570196669966921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100536 (n + 1) * ((n : ℤ) - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029699.P9148570196669966921

namespace A029699

/-- `∑[A100536(n+1)*(n-1)+1]` -/
def P9148570196669966921.Spec : Prop :=
  ∀ n, P9148570196669966921.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9148570196669966921.correct : P9148570196669966921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P9148570196669966921.f1, A029699.P9148570196669966921.a, A029699.P1867875014966050622.a] [A100536, A100536.P12167223128897193754.a]

end A029699

/-! ## A029699.P16414347231452044999

`(A115067(n+1)+n-4)*∑[n]`
-/

namespace A029699.P16414347231452044999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A115067 (n + 1) + ((n : ℤ) - 4)) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A029699.P16414347231452044999

namespace A029699

/-- `(A115067(n+1)+n-4)*∑[n]` -/
def P16414347231452044999.Spec : Prop :=
  ∀ n, P16414347231452044999.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16414347231452044999.correct : P16414347231452044999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P16414347231452044999.f1, A029699.P16414347231452044999.a, A029699.P1867875014966050622.a] [A115067, A115067.P3639683867303312803.a]

end A029699

/-! ## A029699.P7318184901771097406

`∑[A249354(n)]-3*n*(n+1)`
-/

namespace A029699.P7318184901771097406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249354 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (3 * n * (n + 1) : ℤ)

end

end A029699.P7318184901771097406

namespace A029699

/-- `∑[A249354(n)]-3*n*(n+1)` -/
def P7318184901771097406.Spec : Prop :=
  ∀ n, P7318184901771097406.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7318184901771097406.correct : P7318184901771097406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P7318184901771097406.f1, A029699.P7318184901771097406.a, A029699.P1867875014966050622.a] [A249354, A249354.P14794765986060037338.a]

end A029699

/-! ## A029699.P618140169362324906

`A126274(n)-A090197(n)`
-/

namespace A029699.P618140169362324906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126274 n - A090197 n

end

end A029699.P618140169362324906

namespace A029699

/-- `A126274(n)-A090197(n)` -/
def P618140169362324906.Spec : Prop :=
  ∀ n, P618140169362324906.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P618140169362324906.correct : P618140169362324906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P618140169362324906.a, A029699.P1867875014966050622.a] [A090197, A090197.P16054348597824220922.a, A126274, A126274.P10511103189977053010.a]

end A029699

/-! ## A029699.P10725318346284943873

`A000096(n)*A005449(n)-A005563(n)`
-/

namespace A029699.P10725318346284943873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n * A005449 n - A005563 n

end

end A029699.P10725318346284943873

namespace A029699

/-- `A000096(n)*A005449(n)-A005563(n)` -/
def P10725318346284943873.Spec : Prop :=
  ∀ n, P10725318346284943873.a n = A029699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10725318346284943873.correct : P10725318346284943873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029699] [A029699.P10725318346284943873.a, A029699.P1867875014966050622.a] [A000096, A000096.P6925830517264718723.a, A005449, A005449.P12864083839943164145.a, A005563, A005563.P13300161655551567421.a]

end A029699

/-! ## A029699.P4640549298924035648

`A056105(∑[n])+A000578(n)-(n+1)`
-/

namespace A029699.P4640549298924035648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056105 (∑ j ∈ Finset.range (n + 1), f1 j) + (A000578 n - (n + 1 : ℤ))

end

end A029699.P4640549298924035648

namespace A029699

/-- `A056105(∑[n])+A000578(n)-(n+1)` -/
def P4640549298924035648.Spec : Prop :=
  ∀ n, P4640549298924035648.a n = A029699 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4640549298924035648.correct : P4640549298924035648.Spec := by
  sequence_tactic Tactics.window7_closers_references [A029699] [A029699.P4640549298924035648.f1, A029699.P4640549298924035648.a, A029699.P1867875014966050622.a] [A000578, A000578.P12162961755414704816.a, A056105, A056105.P6848475420530033714.a]

end A029699

/-! ## A029699.P5914562160438516293

`A007531(n+1)+A000567(A000217(n))`
-/

namespace A029699.P5914562160438516293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (n + 1) + A000567 (A000217 n).toNat

end

end A029699.P5914562160438516293

namespace A029699

/-- `A007531(n+1)+A000567(A000217(n))` -/
def P5914562160438516293.Spec : Prop :=
  ∀ n, P5914562160438516293.a n = A029699 (n + 1)

end A029699

