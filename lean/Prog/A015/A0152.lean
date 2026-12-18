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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C003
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A015201: Sum of Gaussian binomial coefficients for q=13.

The programs for A015201, there is no canonical definition to state claims against.
-/

/-! ## A015201.P15685750856349820978

`A000079(n)*A380185(A112005(2*n+1))`
-/

namespace A015201.P15685750856349820978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A380185 (A112005 (2 * n + 1)).toNat

end

end A015201.P15685750856349820978

/-!
# A015203: Sum of Gaussian binomial coefficients for q=15.

The programs for A015203, the canonical program `A015203.P7806458021975386620` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015203 has offset 0).

The definition of A015203 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015203.P7806458021975386620

`2*a(n-1)+a(n-2)*(15^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015203

/-- `2*a(n-1)+a(n-2)*(15^(n-1)-1)` -/
def P7806458021975386620.Spec : Prop :=
  ∀ n, P7806458021975386620.a n = (A015203 n : ℚ)

end A015203

/-!
# A015204: Sum of Gaussian binomial coefficients for q=16.

The programs for A015204, the canonical program `A015204.P442672476880030580` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015204 has offset 0).

The definition of A015204 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015204.P442672476880030580

`2*a(n-1)+a(n-2)*(16^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015204

/-- `2*a(n-1)+a(n-2)*(16^(n-1)-1)` -/
def P442672476880030580.Spec : Prop :=
  ∀ n, P442672476880030580.a n = (A015204 n : ℚ)

end A015204

/-!
# A015205: Inverse of 1196th cyclotomic polynomial.

The programs for A015205, there is no canonical definition to state claims against.
-/

/-! ## A015205.P3043053461864051242

`A015517(n)%A073261(n)`
-/

namespace A015205.P3043053461864051242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015517 n) (A073261 n)

end

end A015205.P3043053461864051242

/-! ## A015205.P17448375346861644745

`A015621(n)%A073261(n)`
-/

namespace A015205.P17448375346861644745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015621 n) (A073261 n)

end

end A015205.P17448375346861644745

/-! ## A015205.P1956041579010403388

`A015933(n)%A073261(n)`
-/

namespace A015205.P1956041579010403388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015933 n) (A073261 n)

end

end A015205.P1956041579010403388

/-! ## A015205.P4567475301176055331

`A016141(n)%A073261(n)`
-/

namespace A015205.P4567475301176055331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016141 n) (A073261 n)

end

end A015205.P4567475301176055331

/-! ## A015205.P12173723659833641793

`A016245(n)%A073261(n)`
-/

namespace A015205.P12173723659833641793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016245 n) (A073261 n)

end

end A015205.P12173723659833641793

/-!
# A015206: Inverse of 1197th cyclotomic polynomial.

The programs for A015206, there is no canonical definition to state claims against.
-/

/-! ## A015206.P16852803373720234481

`A015458(n)^A023108(A276086(n))`
-/

namespace A015206.P16852803373720234481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015458 n : ℚ) ^ (A023108 (A276086 n).toNat : ℤ)

end

end A015206.P16852803373720234481

/-! ## A015206.P12843557646960222050

`A015458(n)^A106610(A369571(n))`
-/

namespace A015206.P12843557646960222050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015458 n : ℚ) ^ (A106610 (A369571 n).toNat : ℤ)

end

end A015206.P12843557646960222050

/-! ## A015206.P3423260122276851061

`A015962(n)+A000122(A068896(n+1))`
-/

namespace A015206.P3423260122276851061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015962 n + A000122 (A068896 (n + 1)).toNat

end

end A015206.P3423260122276851061

/-! ## A015206.P17978993366619712378

`A015458(n)^A322361(A358764(n)+A324895(n))`
-/

namespace A015206.P17978993366619712378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015458 n : ℚ) ^ (A322361 (A358764 n + A324895 n).toNat : ℤ)

end

end A015206.P17978993366619712378

/-! ## A015206.P7731910780092170562

`A007814(2*n+5)+A015458(n)^A322361(A276086(n))`
-/

namespace A015206.P7731910780092170562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007814 (2 * n + 5) : ℚ) + (A015458 n : ℚ) ^ (A322361 (A276086 n).toNat : ℤ)

end

end A015206.P7731910780092170562

/-! ## A015206.P5002530076715499992

`A015962(n)^A015965(A114614(n+1))`
-/

namespace A015206.P5002530076715499992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015962 n : ℚ) ^ (A015965 (A114614 (n + 1)).toNat : ℤ)

end

end A015206.P5002530076715499992

/-! ## A015206.P11985803448179978422

`A015458(n)^A273670(A399965(n)+1)`
-/

namespace A015206.P11985803448179978422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015458 n : ℚ) ^ (A273670 (A399965 n + 1).toNat : ℤ)

end

end A015206.P11985803448179978422

/-! ## A015206.P5569308825504279530

`A000700(val(A294860(n), 2))*A015962(n)`
-/

namespace A015206.P5569308825504279530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (SequenceMachineLib.valuation (A294860 n).toNat 2) * A015962 n

end

end A015206.P5569308825504279530

/-! ## A015206.P8538186011766057013

`A015962(n)^A400184(A399965(n+1))`
-/

namespace A015206.P8538186011766057013
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015962 n : ℚ) ^ (A400184 (A399965 (n + 1)).toNat : ℤ)

end

end A015206.P8538186011766057013

/-!
# A015207: Sum of Gaussian binomial coefficients for q=17.

The programs for A015207, the canonical program `A015207.P1933030821620599368` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015207 has offset 0).

The definition of A015207 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015207.P1933030821620599368

`2*a(n-1)+a(n-2)*(17^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015207

/-- `2*a(n-1)+a(n-2)*(17^(n-1)-1)` -/
def P1933030821620599368.Spec : Prop :=
  ∀ n, P1933030821620599368.a n = (A015207 n : ℚ)

end A015207

/-!
# A015208: Inverse of 1199th cyclotomic polynomial.

The programs for A015208, the canonical program `A015208.P2311126354841875546` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015208 has offset 0).

The definition of A015208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A015208.P2311126354841875546

`abs(A105567(n+1))*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A015208

/-- `abs(A105567(n+1))*a(n-1)` -/
def P2311126354841875546.Spec : Prop :=
  ∀ n, P2311126354841875546.a n = A015208 n

theorem P2311126354841875546.correct : P2311126354841875546.Spec := by
  intro n
  simp only [A015208]

end A015208

/-! ## A015208.P9155138665716387508

`A003966(Δ[A246075(n+3)])`
-/

namespace A015208.P9155138665716387508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003966 (f1 (n + 1) - f1 n).toNat

end

end A015208.P9155138665716387508

namespace A015208

/-- `A003966(Δ[A246075(n+3)])` -/
def P9155138665716387508.Spec : Prop :=
  ∀ n, P9155138665716387508.a n = A015208 n

end A015208

/-! ## A015208.P5234001595911006890

`C(2, ∑[A008496(A008496(n))])`
-/

namespace A015208.P5234001595911006890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008496 (A008496 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A015208.P5234001595911006890

namespace A015208

/-- `C(2, ∑[A008496(A008496(n))])` -/
def P5234001595911006890.Spec : Prop :=
  ∀ n, (P5234001595911006890.a n : ℤ) = A015208 n

end A015208

/-! ## A015208.P4972789416509125838

`A000010(A248782(n+1))%2`
-/

namespace A015208.P4972789416509125838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A248782 (n + 1)).toNat) 2

end

end A015208.P4972789416509125838

namespace A015208

/-- `A000010(A248782(n+1))%2` -/
def P4972789416509125838.Spec : Prop :=
  ∀ n, P4972789416509125838.a n = A015208 n

end A015208

/-! ## A015208.P7177664082500499735

`C(3, A060533(A394028(n+5)))`
-/

namespace A015208.P7177664082500499735
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A060533 (A394028 (n + 5)).toNat).toNat

end

end A015208.P7177664082500499735

namespace A015208

/-- `C(3, A060533(A394028(n+5)))` -/
def P7177664082500499735.Spec : Prop :=
  ∀ n, (P7177664082500499735.a n : ℤ) = A015208 n

end A015208

/-! ## A015208.P10018272099597728544

`C(A151878(n), C(A286316(n), 3))`
-/

namespace A015208.P10018272099597728544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A151878 n).toNat (Nat.choose (A286316 n).toNat 3)

end

end A015208.P10018272099597728544

namespace A015208

/-- `C(A151878(n), C(A286316(n), 3))` -/
def P10018272099597728544.Spec : Prop :=
  ∀ n, (P10018272099597728544.a n : ℤ) = A015208 n

end A015208

/-! ## A015208.P17797726014448838426

`A000007(∑[∑[A320313(n+1)]])`
-/

namespace A015208.P17797726014448838426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320313 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A015208.P17797726014448838426

namespace A015208

/-- `A000007(∑[∑[A320313(n+1)]])` -/
def P17797726014448838426.Spec : Prop :=
  ∀ n, P17797726014448838426.a n = A015208 n

end A015208

/-! ## A015208.P5683799879312630643

`A000035(∏[runs[A225404(n+1)]])`
-/

namespace A015208.P5683799879312630643
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225404 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A015208.P5683799879312630643

namespace A015208

/-- `A000035(∏[runs[A225404(n+1)]])` -/
def P5683799879312630643.Spec : Prop :=
  ∀ n, P5683799879312630643.a n = A015208 n

end A015208

/-! ## A015208.P11109502642201176949

`C(abs(A105567(n+1)), A326465(n))`
-/

namespace A015208.P11109502642201176949
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |A105567 (n + 1)|.toNat (A326465 n).toNat

end

end A015208.P11109502642201176949

namespace A015208

/-- `C(abs(A105567(n+1)), A326465(n))` -/
def P11109502642201176949.Spec : Prop :=
  ∀ n, (P11109502642201176949.a n : ℤ) = A015208 n

end A015208

/-! ## A015208.P3334540305582380574

`C(A115382(A204389(n)), A135585(n))`
-/

namespace A015208.P3334540305582380574
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A115382 (A204389 n).toNat).toNat (A135585 n).toNat

end

end A015208.P3334540305582380574

namespace A015208

/-- `C(A115382(A204389(n)), A135585(n))` -/
def P3334540305582380574.Spec : Prop :=
  ∀ n, (P3334540305582380574.a n : ℤ) = A015208 n

end A015208

/-! ## A015208.P10910427713290688101

`C(A098361(A124752(n)), A326465(n))`
-/

namespace A015208.P10910427713290688101
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A098361 (A124752 n).toNat).toNat (A326465 n).toNat

end

end A015208.P10910427713290688101

namespace A015208

/-- `C(A098361(A124752(n)), A326465(n))` -/
def P10910427713290688101.Spec : Prop :=
  ∀ n, (P10910427713290688101.a n : ℤ) = A015208 n

end A015208

/-!
# A015209: Sum of Gaussian binomial coefficients for q=18.

The programs for A015209, the canonical program `A015209.P12290749710282190318` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015209 has offset 0).

The definition of A015209 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015209.P12290749710282190318

`2*a(n-1)+a(n-2)*(18^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015209

/-- `2*a(n-1)+a(n-2)*(18^(n-1)-1)` -/
def P12290749710282190318.Spec : Prop :=
  ∀ n, P12290749710282190318.a n = (A015209 n : ℚ)

end A015209

/-!
# A015210: Sum of Gaussian binomial coefficients for q=19.

The programs for A015210, the canonical program `A015210.P2498554544577449985` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015210 has offset 0).

The definition of A015210 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015210.P2498554544577449985

`2*a(n-1)+a(n-2)*(19^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015210

/-- `2*a(n-1)+a(n-2)*(19^(n-1)-1)` -/
def P2498554544577449985.Spec : Prop :=
  ∀ n, P2498554544577449985.a n = (A015210 n : ℚ)

end A015210

/-!
# A015211: Sum of Gaussian binomial coefficients for q=20.

The programs for A015211, the canonical program `A015211.P9032222570258869375` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015211 has offset 0).

The definition of A015211 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015211.P9032222570258869375

`2*a(n-1)+a(n-2)*(20^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015211

/-- `2*a(n-1)+a(n-2)*(20^(n-1)-1)` -/
def P9032222570258869375.Spec : Prop :=
  ∀ n, P9032222570258869375.a n = (A015211 n : ℚ)

end A015211

/-!
# A015212: Sum of Gaussian binomial coefficients for q=21.

The programs for A015212, the canonical program `A015212.P3580229685628471536` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015212 has offset 0).

The definition of A015212 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015212.P3580229685628471536

`2*a(n-1)+a(n-2)*(21^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015212

/-- `2*a(n-1)+a(n-2)*(21^(n-1)-1)` -/
def P3580229685628471536.Spec : Prop :=
  ∀ n, P3580229685628471536.a n = (A015212 n : ℚ)

end A015212

/-!
# A015213: Inverse of 1204th cyclotomic polynomial.

The programs for A015213, there is no canonical definition to state claims against.
-/

/-! ## A015213.P3859584416098591762

`A015493(lt[and(6, A144553(n+1)), 6])`
-/

namespace A015213.P3859584416098591762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 6 (A144553 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015493 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A015213.P3859584416098591762

/-!
# A015214: Sum of Gaussian binomial coefficients for q=22.

The programs for A015214, the canonical program `A015214.P10151568165500764292` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015214 has offset 0).

The definition of A015214 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015214.P10151568165500764292

`2*a(n-1)+a(n-2)*(22^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015214

/-- `2*a(n-1)+a(n-2)*(22^(n-1)-1)` -/
def P10151568165500764292.Spec : Prop :=
  ∀ n, P10151568165500764292.a n = (A015214 n : ℚ)

end A015214

/-!
# A015215: Sum of Gaussian binomial coefficients for q=23.

The programs for A015215, the canonical program `A015215.P16983245151394515800` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015215 has offset 0).

The definition of A015215 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015215.P16983245151394515800

`2*a(n-1)+a(n-2)*(23^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015215

/-- `2*a(n-1)+a(n-2)*(23^(n-1)-1)` -/
def P16983245151394515800.Spec : Prop :=
  ∀ n, P16983245151394515800.a n = (A015215 n : ℚ)

end A015215

/-!
# A015216: Inverse of 1207th cyclotomic polynomial.

The programs for A015216, there is no canonical definition to state claims against.
-/

/-! ## A015216.P11833643570659589071

`A014025(C(A091226(n+2), 6))`
-/

namespace A015216.P11833643570659589071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014025 (Nat.choose (A091226 (n + 2)).toNat 6)

end

end A015216.P11833643570659589071

/-!
# A015217: Sum of Gaussian binomial coefficients for q=24.

The programs for A015217, the canonical program `A015217.P16633347595592431871` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015217 has offset 0).

The definition of A015217 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015217.P16633347595592431871

`2*a(n-1)+a(n-2)*(24^(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015217

/-- `2*a(n-1)+a(n-2)*(24^(n-1)-1)` -/
def P16633347595592431871.Spec : Prop :=
  ∀ n, P16633347595592431871.a n = (A015217 n : ℚ)

end A015217

/-!
# A015218: Inverse of 1209th cyclotomic polynomial.

The programs for A015218, there is no canonical definition to state claims against.
-/

/-! ## A015218.P9983262694231930153

`or(A010054(A033046(n)), A016076(n))`
-/

namespace A015218.P9983262694231930153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010054 (A033046 n).toNat) (A016076 n)

end

end A015218.P9983262694231930153

/-!
# A015219: Odd tetrahedral numbers: a(n) = (4*n+1)*(4*n+2)*(4*n+3)/6.

The programs for A015219, the canonical program `A015219.P6521829125013466642` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015219 has offset 0).

The definition of A015219 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*n+1)*(4*n+2)*(4*n+3)/6` (program `A015219.P2844179373451441376`, by `A015219.P2844179373451441376.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015219.P5723953046218986885

`C(4*n+3, 3)`
-/

namespace A015219.P5723953046218986885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 * n + 3) 3

end

end A015219.P5723953046218986885

namespace A015219

/-- `C(4*n+3, 3)` -/
def P5723953046218986885.Spec : Prop :=
  ∀ n, (P5723953046218986885.a n : ℤ) = A015219 n

end A015219

/-! ## A015219.P9602802566712397474

`ogf((1+31x+31x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015219.P9602802566712397474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 31, 31, 1] [1, -4, 6, -4, 1] n

end

end A015219.P9602802566712397474

namespace A015219

/-- `ogf((1+31x+31x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P9602802566712397474.Spec : Prop :=
  ∀ n, P9602802566712397474.a n = A015219 n

/-- Found by the tactic `generating_function`. -/
theorem P9602802566712397474.correct : P9602802566712397474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015219, Nat.add_sub_cancel, A015219.P9602802566712397474.a, A015219.P6521829125013466642.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015219

/-! ## A015219.P2844179373451441376

`(4*n+1)*(4*n+2)*(4*n+3)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A015219.P2844179373451441376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 1) * (4 * n + 2) * (4 * n + 3) : ℚ) / 6

end

end A015219.P2844179373451441376

namespace A015219

/-- `(4*n+1)*(4*n+2)*(4*n+3)/6` -/
def P2844179373451441376.Spec : Prop :=
  ∀ n, P2844179373451441376.a n = (A015219 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2844179373451441376.correct : P2844179373451441376.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A015219, Nat.add_sub_cancel, A015219.P2844179373451441376.a, A015219.P6521829125013466642.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A015219, Nat.add_sub_cancel, A015219.P2844179373451441376.a, A015219.P6521829125013466642.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015219

/-! ## A015219.P6521829125013466642

`64+3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=35, a(2)=165`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015219

/-- `64+3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P6521829125013466642.Spec : Prop :=
  ∀ n, P6521829125013466642.a n = A015219 n

theorem P6521829125013466642.correct : P6521829125013466642.Spec := by
  intro n
  simp only [A015219]

end A015219

/-! ## A015219.P2751837750904297129

`A000447(2*n+1)`
-/

namespace A015219.P2751837750904297129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (2 * n + 1)

end

end A015219.P2751837750904297129

namespace A015219

/-- `A000447(2*n+1)` -/
def P2751837750904297129.Spec : Prop :=
  ∀ n, P2751837750904297129.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2751837750904297129.correct : P2751837750904297129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P2751837750904297129.a, A015219.P6521829125013466642.a] [A000447, A000447.P17250821094733215500.a]

end A015219

/-! ## A015219.P11299479460105655342

`A000292(4*n+1)`
-/

namespace A015219.P11299479460105655342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (4 * n + 1)

end

end A015219.P11299479460105655342

namespace A015219

/-- `A000292(4*n+1)` -/
def P11299479460105655342.Spec : Prop :=
  ∀ n, P11299479460105655342.a n = A015219 n

end A015219

/-! ## A015219.P11698663659690004160

`record[C(xor(3, n), 3)]`
-/

namespace A015219.P11698663659690004160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.xor 3 n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015219.P11698663659690004160

namespace A015219

/-- `record[C(xor(3, n), 3)]` -/
def P11698663659690004160.Spec : Prop :=
  ∀ n, (P11698663659690004160.a n : ℤ) = A015219 n

end A015219

/-! ## A015219.P6576642925271775888

`filter[C(n, 3), #%2]`
-/

namespace A015219.P6576642925271775888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 2 = 1) n)

end

end A015219.P6576642925271775888

namespace A015219

/-- `filter[C(n, 3), #%2]` -/
def P6576642925271775888.Spec : Prop :=
  ∀ n, (P6576642925271775888.a n : ℤ) = A015219 n

end A015219

/-! ## A015219.P3633916101969255797

`or(1, C(xor(3, 4*n), 3))`
-/

namespace A015219.P3633916101969255797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.choose (Nat.xor 3 (4 * n)) 3)

end

end A015219.P3633916101969255797

namespace A015219

/-- `or(1, C(xor(3, 4*n), 3))` -/
def P3633916101969255797.Spec : Prop :=
  ∀ n, (P3633916101969255797.a n : ℤ) = A015219 n

end A015219

/-! ## A015219.P9775239810294411638

`record[C(or(3, n+3), n+3)]`
-/

namespace A015219.P9775239810294411638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 3 (n + 3)) (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015219.P9775239810294411638

namespace A015219

/-- `record[C(or(3, n+3), n+3)]` -/
def P9775239810294411638.Spec : Prop :=
  ∀ n, (P9775239810294411638.a n : ℤ) = A015219 n

end A015219

/-! ## A015219.P2740149930834928642

`xor(1, C(xor(3, 4*n), 3)-1)`
-/

namespace A015219.P2740149930834928642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((Nat.choose (Nat.xor 3 (4 * n)) 3 : ℤ) - 1)

end

end A015219.P2740149930834928642

namespace A015219

/-- `xor(1, C(xor(3, 4*n), 3)-1)` -/
def P2740149930834928642.Spec : Prop :=
  ∀ n, P2740149930834928642.a n = A015219 n

end A015219

/-! ## A015219.P17688929507877782562

`xor(1, xor(1, C(xor(3, 4*n), 3)))`
-/

namespace A015219.P17688929507877782562
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.xor 1 (Nat.choose (Nat.xor 3 (4 * n)) 3))

end

end A015219.P17688929507877782562

namespace A015219

/-- `xor(1, xor(1, C(xor(3, 4*n), 3)))` -/
def P17688929507877782562.Spec : Prop :=
  ∀ n, (P17688929507877782562.a n : ℤ) = A015219 n

end A015219

/-! ## A015219.P9848301183550121365

`sqrt(A014795(n))`
-/

namespace A015219.P9848301183550121365
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014795 n : ℝ)

end

end A015219.P9848301183550121365

namespace A015219

/-- `sqrt(A014795(n))` -/
def P9848301183550121365.Spec : Prop :=
  ∀ n, P9848301183550121365.a n = (A015219 n : ℝ)

end A015219

/-! ## A015219.P2496424182298121781

`∑[A010021(n)]`
-/

namespace A015219.P2496424182298121781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010021 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015219.P2496424182298121781

namespace A015219

/-- `∑[A010021(n)]` -/
def P2496424182298121781.Spec : Prop :=
  ∀ n, P2496424182298121781.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2496424182298121781.correct : P2496424182298121781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P2496424182298121781.f1, A015219.P2496424182298121781.a, A015219.P6521829125013466642.a] [A010021, A010021.P18321663100364544978.a, A008527, A008527.P465163722049944829.a]

end A015219

/-! ## A015219.P2506628419584486127

`∑[A158575(n)]+n`
-/

namespace A015219.P2506628419584486127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158575 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A015219.P2506628419584486127

namespace A015219

/-- `∑[A158575(n)]+n` -/
def P2506628419584486127.Spec : Prop :=
  ∀ n, P2506628419584486127.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2506628419584486127.correct : P2506628419584486127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P2506628419584486127.f1, A015219.P2506628419584486127.a, A015219.P6521829125013466642.a] [A158575, A158575.P14119471849793563473.a]

end A015219

/-! ## A015219.P11393509867453580311

`∑[A010020(n)+n²]`
-/

namespace A015219.P11393509867453580311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010020 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015219.P11393509867453580311

namespace A015219

/-- `∑[A010020(n)+n²]` -/
def P11393509867453580311.Spec : Prop :=
  ∀ n, P11393509867453580311.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11393509867453580311.correct : P11393509867453580311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P11393509867453580311.f1, A015219.P11393509867453580311.a, A015219.P6521829125013466642.a] [A010020, A010020.P6500050128257890655.a]

end A015219

/-! ## A015219.P13626884380965729279

`A006331(n)+A005904(n)`
-/

namespace A015219.P13626884380965729279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 n + A005904 n

end

end A015219.P13626884380965729279

namespace A015219

/-- `A006331(n)+A005904(n)` -/
def P13626884380965729279.Spec : Prop :=
  ∀ n, P13626884380965729279.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13626884380965729279.correct : P13626884380965729279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P13626884380965729279.a, A015219.P6521829125013466642.a] [A005904, A005904.P6150330656000877991.a, A006331, A006331.P17861476964948562924.a]

end A015219

/-! ## A015219.P7786906997947378660

`A267031(n)+A016814(n)`
-/

namespace A015219.P7786906997947378660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267031 n + A016814 n

end

end A015219.P7786906997947378660

namespace A015219

/-- `A267031(n)+A016814(n)` -/
def P7786906997947378660.Spec : Prop :=
  ∀ n, P7786906997947378660.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7786906997947378660.correct : P7786906997947378660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P7786906997947378660.a, A015219.P6521829125013466642.a] [A016814, A016814.P5668709183610020667.a, A267031, A267031.P197408911467712128.a]

end A015219

/-! ## A015219.P5064280025944418924

`A258582(n)+A079588(n)`
-/

namespace A015219.P5064280025944418924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258582 n + A079588 n

end

end A015219.P5064280025944418924

namespace A015219

/-- `A258582(n)+A079588(n)` -/
def P5064280025944418924.Spec : Prop :=
  ∀ n, P5064280025944418924.a n = A015219 n

end A015219

/-! ## A015219.P7394244059984437553

`A100161(n+1)+A084367(n)`
-/

namespace A015219.P7394244059984437553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100161 (n + 1) + A084367 n

end

end A015219.P7394244059984437553

namespace A015219

/-- `A100161(n+1)+A084367(n)` -/
def P7394244059984437553.Spec : Prop :=
  ∀ n, P7394244059984437553.a n = A015219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7394244059984437553.correct : P7394244059984437553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015219] [A015219.P7394244059984437553.a, A015219.P6521829125013466642.a] [A084367, A084367.P17760541641912809913.a, A100161, A100161.P13804008779520357214.a]

end A015219

/-!
# A015220: Even tetrahedral numbers.

The programs for A015220, the canonical program `A015220.P14459921661006471296` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015220 has offset 0).

The definition of A015220 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015220.P916551736160326949

`ogf((4x+6x^2+10x^3+24x^4+10x^5+6x^6+4x^7)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))`
-/

namespace A015220.P916551736160326949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 6, 10, 24, 10, 6, 4] [1, -1, 0, -3, 3, 0, 3, -3, 0, -1, 1] n

end

end A015220.P916551736160326949

namespace A015220

/-- `ogf((4x+6x^2+10x^3+24x^4+10x^5+6x^6+4x^7)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))` -/
def P916551736160326949.Spec : Prop :=
  ∀ n, P916551736160326949.a n = A015220 n

/-- Found by the tactic `generating_function`. -/
theorem P916551736160326949.correct : P916551736160326949.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015220, Nat.add_sub_cancel, A015220.P916551736160326949.a, A015220.P14459921661006471296.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015220

/-! ## A015220.P14459921661006471296

`64+3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=0, a(1)=4, a(2)=10, a(3)=20, a(4)=56, a(5)=84, a(6)=120, a(7)=220, a(8)=286`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015220

/-- `64+3*a(n-3)-3*a(n-6)+a(n-9)` -/
def P14459921661006471296.Spec : Prop :=
  ∀ n, P14459921661006471296.a n = A015220 n

theorem P14459921661006471296.correct : P14459921661006471296.Spec := by
  intro n
  simp only [A015220]

end A015220

/-! ## A015220.P7953406205735078523

`A000292(A004772(n+1))`
-/

namespace A015220.P7953406205735078523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A004772 (n + 1)).toNat

end

end A015220.P7953406205735078523

namespace A015220

/-- `A000292(A004772(n+1))` -/
def P7953406205735078523.Spec : Prop :=
  ∀ n, P7953406205735078523.a n = A015220 n

end A015220

/-! ## A015220.P7305096964668127989

`record[C(n%or(3, n), 3)]`
-/

namespace A015220.P7305096964668127989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n % Nat.lor 3 n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P7305096964668127989

namespace A015220

/-- `record[C(n%or(3, n), 3)]` -/
def P7305096964668127989.Spec : Prop :=
  ∀ n, (P7305096964668127989.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P3111419902577655772

`C(comp[record[lcm(2, n)]]+1, 3)`
-/

namespace A015220.P3111419902577655772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) 3

end

end A015220.P3111419902577655772

namespace A015220

/-- `C(comp[record[lcm(2, n)]]+1, 3)` -/
def P3111419902577655772.Spec : Prop :=
  ∀ n, (P3111419902577655772.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P89004477443415677

`C(floor(4*(n+2)/3), 3)`
-/

namespace A015220.P89004477443415677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊4 * ((n + 2 : ℚ) / 3)⌋.toNat 3

end

end A015220.P89004477443415677

namespace A015220

/-- `C(floor(4*(n+2)/3), 3)` -/
def P89004477443415677.Spec : Prop :=
  ∀ n, (P89004477443415677.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P6364020574782257064

`filter[C(n+2, 3), (-1)^#]`
-/

namespace A015220.P6364020574782257064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1) ^ f1 j = 1) n)

end

end A015220.P6364020574782257064

namespace A015220

/-- `filter[C(n+2, 3), (-1)^#]` -/
def P6364020574782257064.Spec : Prop :=
  ∀ n, (P6364020574782257064.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P10539463389203386397

`record[C(and(n, n+3)/2, 3)]`
-/

namespace A015220.P10539463389203386397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((Nat.land n (n + 3) : ℚ) / 2)).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P10539463389203386397

namespace A015220

/-- `record[C(and(n, n+3)/2, 3)]` -/
def P10539463389203386397.Spec : Prop :=
  ∀ n, (P10539463389203386397.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P18077503694898913032

`sqrt(A014796(n))`
-/

namespace A015220.P18077503694898913032
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014796 n : ℝ)

end

end A015220.P18077503694898913032

namespace A015220

/-- `sqrt(A014796(n))` -/
def P18077503694898913032.Spec : Prop :=
  ∀ n, P18077503694898913032.a n = (A015220 n : ℝ)

end A015220

/-! ## A015220.P18297403683587111448

`∪[A002492(n), A267031(n)]`
-/

namespace A015220.P18297403683587111448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002492 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267031 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A015220.P18297403683587111448

namespace A015220

/-- `∪[A002492(n), A267031(n)]` -/
def P18297403683587111448.Spec : Prop :=
  ∀ n, (P18297403683587111448.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P11540636923930294961

`A000292(ceil(4*n/3))`
-/

namespace A015220.P11540636923930294961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 ⌈4 * ((n : ℚ) / 3)⌉.toNat

end

end A015220.P11540636923930294961

namespace A015220

/-- `A000292(ceil(4*n/3))` -/
def P11540636923930294961.Spec : Prop :=
  ∀ n, P11540636923930294961.a n = A015220 n

end A015220

/-! ## A015220.P5137803581376805953

`record[A000292(n)*A152822(n+1)]`
-/

namespace A015220.P5137803581376805953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n * A152822 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P5137803581376805953

namespace A015220

/-- `record[A000292(n)*A152822(n+1)]` -/
def P5137803581376805953.Spec : Prop :=
  ∀ n, P5137803581376805953.a n = A015220 n

end A015220

/-! ## A015220.P12247984994626435745

`record[A000292(n+1)*A166486(n)]`
-/

namespace A015220.P12247984994626435745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1) * A166486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P12247984994626435745

namespace A015220

/-- `record[A000292(n+1)*A166486(n)]` -/
def P12247984994626435745.Spec : Prop :=
  ∀ n, P12247984994626435745.a n = A015220 n

end A015220

/-! ## A015220.P14213187765528807298

`filter[∑[∑[n]], (-1)^#]`
-/

namespace A015220.P14213187765528807298
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1) ^ f1 j = 1) n)

end

end A015220.P14213187765528807298

namespace A015220

/-- `filter[∑[∑[n]], (-1)^#]` -/
def P14213187765528807298.Spec : Prop :=
  ∀ n, (P14213187765528807298.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P314208874672866053

`record[A000292(A080412(n))]`
-/

namespace A015220.P314208874672866053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A080412 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P314208874672866053

namespace A015220

/-- `record[A000292(A080412(n))]` -/
def P314208874672866053.Spec : Prop :=
  ∀ n, P314208874672866053.a n = A015220 n

end A015220

/-! ## A015220.P2336459758583612170

`record[A000292(A002264(lcm(2, n)))]`
-/

namespace A015220.P2336459758583612170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A002264 (Nat.lcm 2 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P2336459758583612170

namespace A015220

/-- `record[A000292(A002264(lcm(2, n)))]` -/
def P2336459758583612170.Spec : Prop :=
  ∀ n, P2336459758583612170.a n = A015220 n

end A015220

/-! ## A015220.P17525420115746220191

`record[C(A323465(n+1), 3)]`
-/

namespace A015220.P17525420115746220191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A323465 (n + 1)).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P17525420115746220191

namespace A015220

/-- `record[C(A323465(n+1), 3)]` -/
def P17525420115746220191.Spec : Prop :=
  ∀ n, (P17525420115746220191.a n : ℤ) = A015220 n

end A015220

/-! ## A015220.P4650800216982888336

`record[A000292(A002262(2*n+1))]`
-/

namespace A015220.P4650800216982888336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A002262 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P4650800216982888336

namespace A015220

/-- `record[A000292(A002262(2*n+1))]` -/
def P4650800216982888336.Spec : Prop :=
  ∀ n, P4650800216982888336.a n = A015220 n

end A015220

/-! ## A015220.P2633769039875458720

`record[C(A002262(2*(n+1)), 3)]`
-/

namespace A015220.P2633769039875458720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002262 (2 * (n + 1))).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015220.P2633769039875458720

namespace A015220

/-- `record[C(A002262(2*(n+1)), 3)]` -/
def P2633769039875458720.Spec : Prop :=
  ∀ n, (P2633769039875458720.a n : ℤ) = A015220 n

end A015220

/-!
# A015221: Odd square pyramidal numbers.

The programs for A015221, the canonical program `A015221.P17996367850377908959` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015221 has offset 0).

The definition of A015221 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015221.P2103543262420386639

`ogf((1+4x+47x^2+24x^3+47x^4+4x^5+x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A015221.P2103543262420386639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 47, 24, 47, 4, 1] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A015221.P2103543262420386639

namespace A015221

/-- `ogf((1+4x+47x^2+24x^3+47x^4+4x^5+x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P2103543262420386639.Spec : Prop :=
  ∀ n, P2103543262420386639.a n = A015221 n

/-- Found by the tactic `generating_function`. -/
theorem P2103543262420386639.correct : P2103543262420386639.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015221, Nat.add_sub_cancel, A015221.P2103543262420386639.a, A015221.P17996367850377908959.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015221

/-! ## A015221.P17996367850377908959

`3*a(n-2)-3*a(n-4)+a(n-6)+128` with `a(0)=1, a(1)=5, a(2)=55, a(3)=91, a(4)=285, a(5)=385`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015221

/-- `3*a(n-2)-3*a(n-4)+a(n-6)+128` -/
def P17996367850377908959.Spec : Prop :=
  ∀ n, P17996367850377908959.a n = A015221 n

theorem P17996367850377908959.correct : P17996367850377908959.Spec := by
  intro n
  simp only [A015221]

end A015221

/-! ## A015221.P18244727480046644804

`C(2*(comp[or(2, n)]+2), 3)/4`
-/

namespace A015221.P18244727480046644804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2)) 3 : ℚ) / 4

end

end A015221.P18244727480046644804

namespace A015221

/-- `C(2*(comp[or(2, n)]+2), 3)/4` -/
def P18244727480046644804.Spec : Prop :=
  ∀ n, P18244727480046644804.a n = (A015221 n : ℚ)

end A015221

/-! ## A015221.P1193858399823608770

`sqrt(A014797(n))`
-/

namespace A015221.P1193858399823608770
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014797 n : ℝ)

end

end A015221.P1193858399823608770

namespace A015221

/-- `sqrt(A014797(n))` -/
def P1193858399823608770.Spec : Prop :=
  ∀ n, P1193858399823608770.a n = (A015221 n : ℝ)

end A015221

/-! ## A015221.P9287867049704052307

`filter[∑[n²], #%2]`
-/

namespace A015221.P9287867049704052307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 2 = 1) n)

end

end A015221.P9287867049704052307

namespace A015221

/-- `filter[∑[n²], #%2]` -/
def P9287867049704052307.Spec : Prop :=
  ∀ n, (P9287867049704052307.a n : ℤ) = A015221 n

end A015221

/-! ## A015221.P16464877867828621982

`filter[∑[n²], gcd(2, #)]`
-/

namespace A015221.P16464877867828621982
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 2 (f1 j) = 1) n)

end

end A015221.P16464877867828621982

namespace A015221

/-- `filter[∑[n²], gcd(2, #)]` -/
def P16464877867828621982.Spec : Prop :=
  ∀ n, (P16464877867828621982.a n : ℤ) = A015221 n

end A015221

/-! ## A015221.P15691164762712428269

`filter[∑[n²], and(1, #)]`
-/

namespace A015221.P15691164762712428269
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.land 1 (f1 j) = 1) n)

end

end A015221.P15691164762712428269

namespace A015221

/-- `filter[∑[n²], and(1, #)]` -/
def P15691164762712428269.Spec : Prop :=
  ∀ n, (P15691164762712428269.a n : ℤ) = A015221 n

end A015221

/-! ## A015221.P1691805932601447431

`A000330(or(1, n)+n)`
-/

namespace A015221.P1691805932601447431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (Nat.lor 1 n + n)

end

end A015221.P1691805932601447431

namespace A015221

/-- `A000330(or(1, n)+n)` -/
def P1691805932601447431.Spec : Prop :=
  ∀ n, P1691805932601447431.a n = A015221 n

end A015221

/-! ## A015221.P13940423609407215972

`record[∑[(n+1)²]^A057077(n)]`
-/

namespace A015221.P13940423609407215972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) ^ (A057077 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015221.P13940423609407215972

namespace A015221

/-- `record[∑[(n+1)²]^A057077(n)]` -/
def P13940423609407215972.Spec : Prop :=
  ∀ n, P13940423609407215972.a n = (A015221 n : ℚ)

end A015221

/-! ## A015221.P10317876974587790010

`A059270(3*n+char[2*n]-n)/3`
-/

namespace A015221.P10317876974587790010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059270 ((3 * n : ℤ) + (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - (n : ℤ))).toNat : ℚ) / 3

end

end A015221.P10317876974587790010

namespace A015221

/-- `A059270(3*n+char[2*n]-n)/3` -/
def P10317876974587790010.Spec : Prop :=
  ∀ n, P10317876974587790010.a n = (A015221 n : ℚ)

end A015221

/-! ## A015221.P12680986923004215732

`A006918(A047471(n+1))`
-/

namespace A015221.P12680986923004215732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (A047471 (n + 1)).toNat

end

end A015221.P12680986923004215732

namespace A015221

/-- `A006918(A047471(n+1))` -/
def P12680986923004215732.Spec : Prop :=
  ∀ n, P12680986923004215732.a n = A015221 n

end A015221

/-! ## A015221.P4888147311723140949

`A011842(A047406(n+1))`
-/

namespace A015221.P4888147311723140949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011842 (A047406 (n + 1)).toNat

end

end A015221.P4888147311723140949

namespace A015221

/-- `A011842(A047406(n+1))` -/
def P4888147311723140949.Spec : Prop :=
  ∀ n, P4888147311723140949.a n = A015221 n

end A015221

/-! ## A015221.P2416644587709746422

`A032801(A047550(n+1))`
-/

namespace A015221.P2416644587709746422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032801 (A047550 (n + 1)).toNat

end

end A015221.P2416644587709746422

namespace A015221

/-- `A032801(A047550(n+1))` -/
def P2416644587709746422.Spec : Prop :=
  ∀ n, P2416644587709746422.a n = A015221 n

end A015221

/-! ## A015221.P16216425056231735880

`A060422(A047621(n+1))`
-/

namespace A015221.P16216425056231735880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060422 (A047621 (n + 1)).toNat

end

end A015221.P16216425056231735880

namespace A015221

/-- `A060422(A047621(n+1))` -/
def P16216425056231735880.Spec : Prop :=
  ∀ n, P16216425056231735880.a n = A015221 n

end A015221

/-! ## A015221.P12720659524894049984

`A363269(A047463(n+1))`
-/

namespace A015221.P12720659524894049984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363269 (A047463 (n + 1)).toNat

end

end A015221.P12720659524894049984

namespace A015221

/-- `A363269(A047463(n+1))` -/
def P12720659524894049984.Spec : Prop :=
  ∀ n, P12720659524894049984.a n = A015221 n

end A015221

/-!
# A015222: Even square pyramidal numbers.

The programs for A015222, the canonical program `A015222.P10850058930109427939` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015222 has offset 1).

The definition of A015222 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015222.P855890598429424686

`ogf((14+16x+68x^2+16x^3+14x^4)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A015222.P855890598429424686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, 16, 68, 16, 14] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A015222.P855890598429424686

namespace A015222

/-- `ogf((14+16x+68x^2+16x^3+14x^4)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P855890598429424686.Spec : Prop :=
  ∀ n, P855890598429424686.a n = A015222 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P855890598429424686.correct : P855890598429424686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015222, Nat.add_sub_cancel, A015222.P855890598429424686.a, A015222.P10850058930109427939.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015222

/-! ## A015222.P10850058930109427939

`3*a(n-2)-3*a(n-4)+a(n-6)+128` with `a(0)=14, a(1)=30, a(2)=140, a(3)=204, a(4)=506, a(5)=650`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015222

/-- `3*a(n-2)-3*a(n-4)+a(n-6)+128` -/
def P10850058930109427939.Spec : Prop :=
  ∀ n, P10850058930109427939.a n = A015222 (n + 1)

theorem P10850058930109427939.correct : P10850058930109427939.Spec := by
  intro n
  simp only [A015222, Nat.add_sub_cancel]

end A015222

/-! ## A015222.P12161534383227581116

`sqrt(A014798(n))`
-/

namespace A015222.P12161534383227581116
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014798 n : ℝ)

end

end A015222.P12161534383227581116

namespace A015222

/-- `sqrt(A014798(n))` -/
def P12161534383227581116.Spec : Prop :=
  ∀ n, P12161534383227581116.a n = (A015222 (n + 1) : ℝ)

end A015222

/-! ## A015222.P5022760108457385700

`filter[∑[(n+1)²], (-1)^#]`
-/

namespace A015222.P5022760108457385700
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1) ^ f1 j = 1) n)

end

end A015222.P5022760108457385700

namespace A015222

/-- `filter[∑[(n+1)²], (-1)^#]` -/
def P5022760108457385700.Spec : Prop :=
  ∀ n, (P5022760108457385700.a n : ℤ) = A015222 (n + 1)

end A015222

/-! ## A015222.P2589203252569687658

`A000330(record[1+or(2, n)])`
-/

namespace A015222.P2589203252569687658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.lor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A015222.P2589203252569687658

namespace A015222

/-- `A000330(record[1+or(2, n)])` -/
def P2589203252569687658.Spec : Prop :=
  ∀ n, P2589203252569687658.a n = A015222 (n + 1)

end A015222

/-! ## A015222.P1975412347424415212

`A115391(A154708(n+1))`
-/

namespace A015222.P1975412347424415212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115391 (A154708 (n + 1)).toNat

end

end A015222.P1975412347424415212

namespace A015222

/-- `A115391(A154708(n+1))` -/
def P1975412347424415212.Spec : Prop :=
  ∀ n, P1975412347424415212.a n = A015222 (n + 1)

end A015222

/-! ## A015222.P6660417307012466840

`A006918(A047550(n+1))`
-/

namespace A015222.P6660417307012466840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (A047550 (n + 1)).toNat

end

end A015222.P6660417307012466840

namespace A015222

/-- `A006918(A047550(n+1))` -/
def P6660417307012466840.Spec : Prop :=
  ∀ n, P6660417307012466840.a n = A015222 (n + 1)

end A015222

/-! ## A015222.P5528007325851503204

`A363269(A047451(n+2))`
-/

namespace A015222.P5528007325851503204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363269 (A047451 (n + 2)).toNat

end

end A015222.P5528007325851503204

namespace A015222

/-- `A363269(A047451(n+2))` -/
def P5528007325851503204.Spec : Prop :=
  ∀ n, P5528007325851503204.a n = A015222 (n + 1)

end A015222

/-! ## A015222.P13633395752763361999

`A060422(A047522(n+2))`
-/

namespace A015222.P13633395752763361999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060422 (A047522 (n + 2)).toNat

end

end A015222.P13633395752763361999

namespace A015222

/-- `A060422(A047522(n+2))` -/
def P13633395752763361999.Spec : Prop :=
  ∀ n, P13633395752763361999.a n = A015222 (n + 1)

end A015222

/-! ## A015222.P18239794488631060466

`A060432(A014494(n+1))`
-/

namespace A015222.P18239794488631060466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060432 (A014494 (n + 1)).toNat

end

end A015222.P18239794488631060466

namespace A015222

/-- `A060432(A014494(n+1))` -/
def P18239794488631060466.Spec : Prop :=
  ∀ n, P18239794488631060466.a n = A015222 (n + 1)

end A015222

/-!
# A015223: Odd pentagonal pyramidal numbers.

The programs for A015223, the canonical program `A015223.P4177858037070881700` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015223 has offset 0).

The definition of A015223 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015223.P16245268013372507322

`ogf((1+71x+111x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015223.P16245268013372507322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 71, 111, 9] [1, -4, 6, -4, 1] n

end

end A015223.P16245268013372507322

namespace A015223

/-- `ogf((1+71x+111x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P16245268013372507322.Spec : Prop :=
  ∀ n, P16245268013372507322.a n = A015223 n

/-- Found by the tactic `generating_function`. -/
theorem P16245268013372507322.correct : P16245268013372507322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015223, Nat.add_sub_cancel, A015223.P16245268013372507322.a, A015223.P4177858037070881700.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015223

/-! ## A015223.P4177858037070881700

`(2*n+1)*(4*n+1)²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015223

/-- `(2*n+1)*(4*n+1)²` -/
def P4177858037070881700.Spec : Prop :=
  ∀ n, (P4177858037070881700.a n : ℤ) = A015223 n

theorem P4177858037070881700.correct : P4177858037070881700.Spec := by
  intro n
  simp only [A015223]

end A015223

/-! ## A015223.P3075571393238001942

`3*a(n-1)-3*a(n-2)+a(n-3)+192` with `a(0)=1, a(1)=75, a(2)=405`
-/

namespace A015223.P3075571393238001942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 75, 405] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + 192

end

end A015223.P3075571393238001942

namespace A015223

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+192` -/
def P3075571393238001942.Spec : Prop :=
  ∀ n, P3075571393238001942.a n = A015223 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3075571393238001942.correct : P3075571393238001942.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A015223, Nat.add_sub_cancel, A015223.P3075571393238001942.a, A015223.P4177858037070881700.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A015223, Nat.add_sub_cancel, A015223.P3075571393238001942.a, A015223.P4177858037070881700.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015223

/-! ## A015223.P12879142270996411743

`A130656(4*n+1)`
-/

namespace A015223.P12879142270996411743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130656 (4 * n + 1)

end

end A015223.P12879142270996411743

namespace A015223

/-- `A130656(4*n+1)` -/
def P12879142270996411743.Spec : Prop :=
  ∀ n, P12879142270996411743.a n = A015223 n

end A015223

/-! ## A015223.P106773580137404331

`lcm((4*n+1)², Δ[n²])`
-/

namespace A015223.P106773580137404331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((4 * n + 1) ^ 2 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A015223.P106773580137404331

namespace A015223

/-- `lcm((4*n+1)², Δ[n²])` -/
def P106773580137404331.Spec : Prop :=
  ∀ n, (P106773580137404331.a n : ℤ) = A015223 n

end A015223

/-! ## A015223.P7977613141329346368

`xor(1, 4*n)²*Δ[n²]`
-/

namespace A015223.P7977613141329346368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (4 * n) ^ 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A015223.P7977613141329346368

namespace A015223

/-- `xor(1, 4*n)²*Δ[n²]` -/
def P7977613141329346368.Spec : Prop :=
  ∀ n, P7977613141329346368.a n = A015223 n

end A015223

/-! ## A015223.P15851387725458665368

`Δ[C(2*n, 2)]²*Δ[n²]`
-/

namespace A015223.P15851387725458665368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A015223.P15851387725458665368

namespace A015223

/-- `Δ[C(2*n, 2)]²*Δ[n²]` -/
def P15851387725458665368.Spec : Prop :=
  ∀ n, P15851387725458665368.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P15851387725458665368.correct : P15851387725458665368.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P15851387725458665368.f1, A015223.P15851387725458665368.f2, A015223.P15851387725458665368.a, A015223.P4177858037070881700.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P600402398473914305

`sqrt(A014799(n))`
-/

namespace A015223.P600402398473914305
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014799 n : ℝ)

end

end A015223.P600402398473914305

namespace A015223

/-- `sqrt(A014799(n))` -/
def P600402398473914305.Spec : Prop :=
  ∀ n, P600402398473914305.a n = (A015223 n : ℝ)

end A015223

/-! ## A015223.P8956144816230303725

`A014634(n)²/Δ[n²]`
-/

namespace A015223.P8956144816230303725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014634 n ^ 2 : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A015223.P8956144816230303725

namespace A015223

/-- `A014634(n)²/Δ[n²]` -/
def P8956144816230303725.Spec : Prop :=
  ∀ n, P8956144816230303725.a n = (A015223 n : ℚ)

end A015223

/-! ## A015223.P917875589066856127

`A014771(n+1)/Δ[n²]`
-/

namespace A015223.P917875589066856127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014771 (n + 1) : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A015223.P917875589066856127

namespace A015223

/-- `A014771(n+1)/Δ[n²]` -/
def P917875589066856127.Spec : Prop :=
  ∀ n, P917875589066856127.a n = (A015223 n : ℚ)

end A015223

/-! ## A015223.P9805699766691302018

`A316224(n)+A033591(n)`
-/

namespace A015223.P9805699766691302018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316224 n + A033591 n

end

end A015223.P9805699766691302018

namespace A015223

/-- `A316224(n)+A033591(n)` -/
def P9805699766691302018.Spec : Prop :=
  ∀ n, P9805699766691302018.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P9805699766691302018.correct : P9805699766691302018.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P9805699766691302018.a, A015223.P4177858037070881700.a, A033591, A033591.P12810568784023190580.a, A316224, A316224.P13763735533833760107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P15584205761173125387

`A349682(n)-A084367(n)`
-/

namespace A015223.P15584205761173125387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349682 n - A084367 n

end

end A015223.P15584205761173125387

namespace A015223

/-- `A349682(n)-A084367(n)` -/
def P15584205761173125387.Spec : Prop :=
  ∀ n, P15584205761173125387.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P15584205761173125387.correct : P15584205761173125387.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P15584205761173125387.a, A015223.P4177858037070881700.a, A084367, A084367.P17760541641912809913.a, A349682, A349682.P2633105582033685271.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P8569634038702026797

`sqrt(A016754(n)*A016816(n))`
-/

namespace A015223.P8569634038702026797
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A016754 n * A016816 n : ℝ)

end

end A015223.P8569634038702026797

namespace A015223

/-- `sqrt(A016754(n)*A016816(n))` -/
def P8569634038702026797.Spec : Prop :=
  ∀ n, P8569634038702026797.a n = (A015223 n : ℝ)

end A015223

/-! ## A015223.P544830006886555537

`A393192(n+1)+A014635(n)`
-/

namespace A015223.P544830006886555537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393192 (n + 1) + A014635 n

end

end A015223.P544830006886555537

namespace A015223

/-- `A393192(n+1)+A014635(n)` -/
def P544830006886555537.Spec : Prop :=
  ∀ n, P544830006886555537.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P544830006886555537.correct : P544830006886555537.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P544830006886555537.a, A015223.P4177858037070881700.a, A014635, A014635.P12617269699985302371.a, A393192, A393192.P1074485609385906581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P18041413089295229738

`A280059(n)+2*A316224(n)`
-/

namespace A015223.P18041413089295229738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280059 n + 2 * A316224 n

end

end A015223.P18041413089295229738

namespace A015223

/-- `A280059(n)+2*A316224(n)` -/
def P18041413089295229738.Spec : Prop :=
  ∀ n, P18041413089295229738.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P18041413089295229738.correct : P18041413089295229738.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P18041413089295229738.a, A015223.P4177858037070881700.a, A280059, A280059.P842335069521915048.a, A316224, A316224.P13763735533833760107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P14381067287582531569

`(A016815(n)+A016814(n))/2`
-/

namespace A015223.P14381067287582531569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016815 n + A016814 n : ℚ) / 2

end

end A015223.P14381067287582531569

namespace A015223

/-- `(A016815(n)+A016814(n))/2` -/
def P14381067287582531569.Spec : Prop :=
  ∀ n, P14381067287582531569.a n = (A015223 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14381067287582531569.correct : P14381067287582531569.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P14381067287582531569.a, A015223.P4177858037070881700.a, A016814, A016814.P5668709183610020667.a, A016815, A016815.P10670090077902171970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P3654305749598145433

`2*A033591(n)-A280059(n)`
-/

namespace A015223.P3654305749598145433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033591 n - A280059 n

end

end A015223.P3654305749598145433

namespace A015223

/-- `2*A033591(n)-A280059(n)` -/
def P3654305749598145433.Spec : Prop :=
  ∀ n, P3654305749598145433.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P3654305749598145433.correct : P3654305749598145433.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P3654305749598145433.a, A015223.P4177858037070881700.a, A033591, A033591.P12810568784023190580.a, A280059, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P4171120781567516331

`A280059(n)+n*A157870(n)`
-/

namespace A015223.P4171120781567516331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280059 n + (n : ℤ) * A157870 n

end

end A015223.P4171120781567516331

namespace A015223

/-- `A280059(n)+n*A157870(n)` -/
def P4171120781567516331.Spec : Prop :=
  ∀ n, P4171120781567516331.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P4171120781567516331.correct : P4171120781567516331.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P4171120781567516331.a, A015223.P4177858037070881700.a, A157870, A157870.P6469800247760931367.a, A280059, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-! ## A015223.P1989617047791116258

`n*Δ[A267031(n)]+1`
-/

namespace A015223.P1989617047791116258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267031 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n) + 1

end

end A015223.P1989617047791116258

namespace A015223

/-- `n*Δ[A267031(n)]+1` -/
def P1989617047791116258.Spec : Prop :=
  ∀ n, P1989617047791116258.a n = A015223 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1989617047791116258.correct : P1989617047791116258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015223] [A015223.P1989617047791116258.f1, A015223.P1989617047791116258.a, A015223.P4177858037070881700.a] [A267031, A267031.P197408911467712128.a]

end A015223

/-! ## A015223.P12233195688714095431

`A139757(2*n)`
-/

namespace A015223.P12233195688714095431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139757 (2 * n)

end

end A015223.P12233195688714095431

namespace A015223

/-- `A139757(2*n)` -/
def P12233195688714095431.Spec : Prop :=
  ∀ n, P12233195688714095431.a n = A015223 n

/-- Found by the tactic `unfold_references`. -/
theorem P12233195688714095431.correct : P12233195688714095431.Spec := by
  intro n
  simp only [A015223, Nat.add_sub_cancel, A015223.P12233195688714095431.a, A015223.P4177858037070881700.a, A139757, A139757.P12680836282204562874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015223

/-!
# A015224: Even pentagonal pyramidal numbers.

The programs for A015224, the canonical program `A015224.P12564138343036787669` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015224 has offset 0).

The definition of A015224 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015224.P6489620454069853554

`ogf((6x+12x^2+22x^3+68x^4+34x^5+26x^6+22x^7+2x^8)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))`
-/

namespace A015224.P6489620454069853554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 12, 22, 68, 34, 26, 22, 2] [1, -1, 0, -3, 3, 0, 3, -3, 0, -1, 1] n

end

end A015224.P6489620454069853554

namespace A015224

/-- `ogf((6x+12x^2+22x^3+68x^4+34x^5+26x^6+22x^7+2x^8)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))` -/
def P6489620454069853554.Spec : Prop :=
  ∀ n, P6489620454069853554.a n = A015224 n

/-- Found by the tactic `generating_function`. -/
theorem P6489620454069853554.correct : P6489620454069853554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015224, Nat.add_sub_cancel, A015224.P6489620454069853554.a, A015224.P12564138343036787669.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015224

/-! ## A015224.P12564138343036787669

`3*a(n-3)-3*a(n-6)+a(n-9)+192` with `a(0)=0, a(1)=6, a(2)=18, a(3)=40, a(4)=126, a(5)=196, a(6)=288, a(7)=550, a(8)=726`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015224

/-- `3*a(n-3)-3*a(n-6)+a(n-9)+192` -/
def P12564138343036787669.Spec : Prop :=
  ∀ n, P12564138343036787669.a n = A015224 n

theorem P12564138343036787669.correct : P12564138343036787669.Spec := by
  intro n
  simp only [A015224]

end A015224

/-! ## A015224.P14324993778417865766

`A002411(A004772(n+1))`
-/

namespace A015224.P14324993778417865766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 (A004772 (n + 1)).toNat

end

end A015224.P14324993778417865766

namespace A015224

/-- `A002411(A004772(n+1))` -/
def P14324993778417865766.Spec : Prop :=
  ∀ n, P14324993778417865766.a n = A015224 n

end A015224

/-! ## A015224.P3448173966227498717

`filter[(n+1)/2*n², (-1)^#]`
-/

namespace A015224.P3448173966227498717
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1 : ℝ) ^ (f1 j : ℝ) = 1) n)

end

end A015224.P3448173966227498717

namespace A015224

/-- `filter[(n+1)/2*n², (-1)^#]` -/
def P3448173966227498717.Spec : Prop :=
  ∀ n, P3448173966227498717.a n = (A015224 n : ℚ)

end A015224

/-! ## A015224.P16077610895236514625

`sqrt(A014800(n))`
-/

namespace A015224.P16077610895236514625
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014800 n : ℝ)

end

end A015224.P16077610895236514625

namespace A015224

/-- `sqrt(A014800(n))` -/
def P16077610895236514625.Spec : Prop :=
  ∀ n, P16077610895236514625.a n = (A015224 n : ℝ)

end A015224

/-! ## A015224.P15066081234388253603

`ceil(4*n/3)*A000217(ceil(4*n/3))`
-/

namespace A015224.P15066081234388253603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈4 * ((n : ℚ) / 3)⌉ * A000217 ⌈4 * ((n : ℚ) / 3)⌉.toNat

end

end A015224.P15066081234388253603

namespace A015224

/-- `ceil(4*n/3)*A000217(ceil(4*n/3))` -/
def P15066081234388253603.Spec : Prop :=
  ∀ n, P15066081234388253603.a n = A015224 n

end A015224

/-! ## A015224.P15369585011619540037

`record[(n+1)%A145979(n)*∑[n+1]]`
-/

namespace A015224.P15369585011619540037
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A145979 n) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015224.P15369585011619540037

namespace A015224

/-- `record[(n+1)%A145979(n)*∑[n+1]]` -/
def P15369585011619540037.Spec : Prop :=
  ∀ n, P15369585011619540037.a n = A015224 n

end A015224

/-! ## A015224.P16644960019807458825

`A002411(comp[4*n+1])`
-/

namespace A015224.P16644960019807458825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A015224.P16644960019807458825

namespace A015224

/-- `A002411(comp[4*n+1])` -/
def P16644960019807458825.Spec : Prop :=
  ∀ n, P16644960019807458825.a n = A015224 n

end A015224

/-! ## A015224.P4539446724145493557

`record[n%A092486(n+1)*∑[n]]`
-/

namespace A015224.P4539446724145493557
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A092486 (n + 1)) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015224.P4539446724145493557

namespace A015224

/-- `record[n%A092486(n+1)*∑[n]]` -/
def P4539446724145493557.Spec : Prop :=
  ∀ n, P4539446724145493557.a n = A015224 n

end A015224

/-! ## A015224.P4234311510980648406

`record[lcm(n+1, A000124(n))-∑[n+1]]`
-/

namespace A015224.P4234311510980648406
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A000124 n) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015224.P4234311510980648406

namespace A015224

/-- `record[lcm(n+1, A000124(n))-∑[n+1]]` -/
def P4234311510980648406.Spec : Prop :=
  ∀ n, P4234311510980648406.a n = A015224 n

end A015224

/-! ## A015224.P8399257866667976516

`record[A000217(A080412(n))*A080412(n)]`
-/

namespace A015224.P8399257866667976516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A080412 n).toNat * A080412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015224.P8399257866667976516

namespace A015224

/-- `record[A000217(A080412(n))*A080412(n)]` -/
def P8399257866667976516.Spec : Prop :=
  ∀ n, P8399257866667976516.a n = A015224 n

end A015224

/-! ## A015224.P1330281708883605447

`A000217(A004523(2*n+1))*A004523(2*n+1)`
-/

namespace A015224.P1330281708883605447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A004523 (2 * n + 1)).toNat * A004523 (2 * n + 1)

end

end A015224.P1330281708883605447

namespace A015224

/-- `A000217(A004523(2*n+1))*A004523(2*n+1)` -/
def P1330281708883605447.Spec : Prop :=
  ∀ n, P1330281708883605447.a n = A015224 n

end A015224

/-! ## A015224.P6008387210371403371

`A000217(A322042(2*n+1))*A322042(2*n+1)`
-/

namespace A015224.P6008387210371403371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A322042 (2 * n + 1)).toNat * A322042 (2 * n + 1)

end

end A015224.P6008387210371403371

namespace A015224

/-- `A000217(A322042(2*n+1))*A322042(2*n+1)` -/
def P6008387210371403371.Spec : Prop :=
  ∀ n, P6008387210371403371.a n = A015224 n

end A015224

/-! ## A015224.P16655692248794557094

`A188067(A047407(n+1))`
-/

namespace A015224.P16655692248794557094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188067 (A047407 (n + 1)).toNat

end

end A015224.P16655692248794557094

namespace A015224

/-- `A188067(A047407(n+1))` -/
def P16655692248794557094.Spec : Prop :=
  ∀ n, P16655692248794557094.a n = A015224 n

end A015224

/-! ## A015224.P9381994265562190025

`A028724(A047395(n+2))`
-/

namespace A015224.P9381994265562190025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028724 (A047395 (n + 2)).toNat

end

end A015224.P9381994265562190025

namespace A015224

/-- `A028724(A047395(n+2))` -/
def P9381994265562190025.Spec : Prop :=
  ∀ n, P9381994265562190025.a n = A015224 n

end A015224

/-! ## A015224.P5394591231782850592

`A000217(A285870(4*n))*A285870(4*n)`
-/

namespace A015224.P5394591231782850592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A285870 (4 * n)).toNat * A285870 (4 * n)

end

end A015224.P5394591231782850592

namespace A015224

/-- `A000217(A285870(4*n))*A285870(4*n)` -/
def P5394591231782850592.Spec : Prop :=
  ∀ n, P5394591231782850592.a n = A015224 n

end A015224

/-! ## A015224.P11581327519972309965

`A285870(2*n)*A285872(2*n+1)*A285870(4*n)`
-/

namespace A015224.P11581327519972309965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285870 (2 * n) * A285872 (2 * n + 1) * A285870 (4 * n)

end

end A015224.P11581327519972309965

namespace A015224

/-- `A285870(2*n)*A285872(2*n+1)*A285870(4*n)` -/
def P11581327519972309965.Spec : Prop :=
  ∀ n, P11581327519972309965.a n = A015224 n

end A015224

/-! ## A015224.P3023878311559606748

`record[A000217(A002262(2*n+1))*A002262(2*n+1)]`
-/

namespace A015224.P3023878311559606748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A002262 (2 * n + 1)).toNat * A002262 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015224.P3023878311559606748

namespace A015224

/-- `record[A000217(A002262(2*n+1))*A002262(2*n+1)]` -/
def P3023878311559606748.Spec : Prop :=
  ∀ n, P3023878311559606748.a n = A015224 n

end A015224

/-!
# A015225: Odd hexagonal pyramidal numbers.

The programs for A015225, the canonical program `A015225.P15182541461651665797` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015225 has offset 1).

The definition of A015225 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015225.P6287493154270272980

`ogf((1+6x+85x^2+48x^3+103x^4+10x^5+3x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A015225.P6287493154270272980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 85, 48, 103, 10, 3] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A015225.P6287493154270272980

namespace A015225

/-- `ogf((1+6x+85x^2+48x^3+103x^4+10x^5+3x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P6287493154270272980.Spec : Prop :=
  ∀ n, P6287493154270272980.a n = A015225 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6287493154270272980.correct : P6287493154270272980.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015225, Nat.add_sub_cancel, A015225.P6287493154270272980.a, A015225.P15182541461651665797.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015225

/-! ## A015225.P15182541461651665797

`3*a(n-2)-3*a(n-4)+a(n-6)+256` with `a(0)=1, a(1)=7, a(2)=95, a(3)=161, a(4)=525, a(5)=715`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015225

/-- `3*a(n-2)-3*a(n-4)+a(n-6)+256` -/
def P15182541461651665797.Spec : Prop :=
  ∀ n, P15182541461651665797.a n = A015225 (n + 1)

theorem P15182541461651665797.correct : P15182541461651665797.Spec := by
  intro n
  simp only [A015225, Nat.add_sub_cancel]

end A015225

/-! ## A015225.P11286265947693757049

`sqrt(A014801(n))`
-/

namespace A015225.P11286265947693757049
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014801 n : ℝ)

end

end A015225.P11286265947693757049

namespace A015225

/-- `sqrt(A014801(n))` -/
def P11286265947693757049.Spec : Prop :=
  ∀ n, P11286265947693757049.a n = (A015225 (n + 1) : ℝ)

end A015225

/-! ## A015225.P2631149979718462572

`A002412(or(1, n)+n)`
-/

namespace A015225.P2631149979718462572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (Nat.lor 1 n + n)

end

end A015225.P2631149979718462572

namespace A015225

/-- `A002412(or(1, n)+n)` -/
def P2631149979718462572.Spec : Prop :=
  ∀ n, P2631149979718462572.a n = A015225 (n + 1)

end A015225

/-! ## A015225.P17289448909101504766

`record[A173196(xor(2, n)+n)]`
-/

namespace A015225.P17289448909101504766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (Nat.xor 2 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015225.P17289448909101504766

namespace A015225

/-- `record[A173196(xor(2, n)+n)]` -/
def P17289448909101504766.Spec : Prop :=
  ∀ n, P17289448909101504766.a n = A015225 (n + 1)

end A015225

/-! ## A015225.P7899227331211742889

`filter[A002623(2*n), #%2]`
-/

namespace A015225.P7899227331211742889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A015225.P7899227331211742889

namespace A015225

/-- `filter[A002623(2*n), #%2]` -/
def P7899227331211742889.Spec : Prop :=
  ∀ n, P7899227331211742889.a n = A015225 (n + 1)

end A015225

/-! ## A015225.P17696744662869989837

`A002623(A047467(n+1))`
-/

namespace A015225.P17696744662869989837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (A047467 (n + 1)).toNat

end

end A015225.P17696744662869989837

namespace A015225

/-- `A002623(A047467(n+1))` -/
def P17696744662869989837.Spec : Prop :=
  ∀ n, P17696744662869989837.a n = A015225 (n + 1)

end A015225

/-! ## A015225.P17529656949189216370

`A023855(A047471(n+1))`
-/

namespace A015225.P17529656949189216370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (A047471 (n + 1)).toNat

end

end A015225.P17529656949189216370

namespace A015225

/-- `A023855(A047471(n+1))` -/
def P17529656949189216370.Spec : Prop :=
  ∀ n, P17529656949189216370.a n = A015225 (n + 1)

end A015225

/-! ## A015225.P3977029746767007051

`A173196(A047463(n+1))`
-/

namespace A015225.P3977029746767007051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (A047463 (n + 1)).toNat

end

end A015225.P3977029746767007051

namespace A015225

/-- `A173196(A047463(n+1))` -/
def P3977029746767007051.Spec : Prop :=
  ∀ n, P3977029746767007051.a n = A015225 (n + 1)

end A015225

/-! ## A015225.P16307824749667353465

`record[ratio[A125233(2*n)]]`
-/

namespace A015225.P16307824749667353465
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125233 (2 * n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015225.P16307824749667353465

namespace A015225

/-- `record[ratio[A125233(2*n)]]` -/
def P16307824749667353465.Spec : Prop :=
  ∀ n, P16307824749667353465.a n = (A015225 (n + 1) : ℚ)

end A015225

/-!
# A015226: Even hexagonal pyramidal numbers.

The programs for A015226, the canonical program `A015226.P15515667176513301738` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015226 has offset 0).

The definition of A015226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A015226.P11250693728864754288

`sqrt(A014803(n))`
-/

namespace A015226.P11250693728864754288
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014803 n : ℝ)

end

end A015226.P11250693728864754288

namespace A015226

/-- `sqrt(A014803(n))` -/
def P11250693728864754288.Spec : Prop :=
  ∀ n, P11250693728864754288.a n = (A015226 n : ℝ)

end A015226

/-! ## A015226.P15515667176513301738

`A002412(record[or(2, n)+1])`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A015226

/-- `A002412(record[or(2, n)+1])` -/
def P15515667176513301738.Spec : Prop :=
  ∀ n, P15515667176513301738.a n = A015226 n

theorem P15515667176513301738.correct : P15515667176513301738.Spec := by
  intro n
  simp only [A015226]

end A015226

/-! ## A015226.P13281216978534681113

`A002623(record[2*xor(2, n)])`
-/

namespace A015226.P13281216978534681113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A015226.P13281216978534681113

namespace A015226

/-- `A002623(record[2*xor(2, n)])` -/
def P13281216978534681113.Spec : Prop :=
  ∀ n, P13281216978534681113.a n = A015226 n

end A015226

/-! ## A015226.P16296476204629719436

`A023855(A047550(n+1))`
-/

namespace A015226.P16296476204629719436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (A047550 (n + 1)).toNat

end

end A015226.P16296476204629719436

namespace A015226

/-- `A023855(A047550(n+1))` -/
def P16296476204629719436.Spec : Prop :=
  ∀ n, P16296476204629719436.a n = A015226 n

end A015226

/-! ## A015226.P9229588907000204780

`A173196(A047451(n+2))`
-/

namespace A015226.P9229588907000204780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (A047451 (n + 2)).toNat

end

end A015226.P9229588907000204780

namespace A015226

/-- `A173196(A047451(n+2))` -/
def P9229588907000204780.Spec : Prop :=
  ∀ n, P9229588907000204780.a n = A015226 n

end A015226

/-! ## A015226.P14234989425120828559

`A125233(A193867(n+2))`
-/

namespace A015226.P14234989425120828559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125233 (A193867 (n + 2)).toNat

end

end A015226.P14234989425120828559

namespace A015226

/-- `A125233(A193867(n+2))` -/
def P14234989425120828559.Spec : Prop :=
  ∀ n, P14234989425120828559.a n = A015226 n

end A015226

/-! ## A015226.P3819489555432253273

`A225010(A381737(n+1))`
-/

namespace A015226.P3819489555432253273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225010 (A381737 (n + 1)).toNat

end

end A015226.P3819489555432253273

namespace A015226

/-- `A225010(A381737(n+1))` -/
def P3819489555432253273.Spec : Prop :=
  ∀ n, P3819489555432253273.a n = A015226 n

end A015226

/-! ## A015226.P10939653878855453840

`A200886(A193868(n+1))`
-/

namespace A015226.P10939653878855453840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200886 (A193868 (n + 1)).toNat

end

end A015226.P10939653878855453840

namespace A015226

/-- `A200886(A193868(n+1))` -/
def P10939653878855453840.Spec : Prop :=
  ∀ n, P10939653878855453840.a n = A015226 n

end A015226

/-!
# A015227: Inverse of 1218th cyclotomic polynomial.

The programs for A015227, there is no canonical definition to state claims against.
-/

/-! ## A015227.P5807736241469817248

`A014618(n)*A033999(n)`
-/

namespace A015227.P5807736241469817248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014618 n * A033999 n

end

end A015227.P5807736241469817248

/-! ## A015227.P12221364150563960894

`A015311(A175427(n+1)%A368959(2*(n+1)))`
-/

namespace A015227.P12221364150563960894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015311 (Int.tmod (A175427 (n + 1)) (A368959 (2 * (n + 1)))).toNat

end

end A015227.P12221364150563960894

/-!
# A015228: Inverse of 1219th cyclotomic polynomial.

The programs for A015228, there is no canonical definition to state claims against.
-/

/-! ## A015228.P15047051223756465434

`A016272(comp[A160411(n+3)+A015862(3*n)])`
-/

namespace A015228.P15047051223756465434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160411 (n + 3) + A015862 (3 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A015228.P15047051223756465434

/-! ## A015228.P5442832582767759460

`A015900((n+6)%A342127(2*(n+1))+2)`
-/

namespace A015228.P5442832582767759460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015900 (Int.tmod (n + 6 : ℤ) (A342127 (2 * (n + 1))) + 2).toNat

end

end A015228.P5442832582767759460

/-! ## A015228.P18028068431428095112

`A016086(A316495(1+n)+2)`
-/

namespace A015228.P18028068431428095112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016086 (A316495 (1 + n) + 2).toNat

end

end A015228.P18028068431428095112

/-! ## A015228.P7651587141722005632

`A016272(A330977(n+1)+A000120(n))`
-/

namespace A015228.P7651587141722005632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (A330977 (n + 1) + A000120 n).toNat

end

end A015228.P7651587141722005632

/-! ## A015228.P11220462563133075901

`A015952(A325368(1+n)+A015952(n))`
-/

namespace A015228.P11220462563133075901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015952 (A325368 (1 + n) + A015952 n).toNat

end

end A015228.P11220462563133075901

/-!
# A015230: Inverse of 1221st cyclotomic polynomial.

The programs for A015230, there is no canonical definition to state claims against.
-/

/-! ## A015230.P11435333586511824035

`A015362(A175427(n+1))`
-/

namespace A015230.P11435333586511824035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015362 (A175427 (n + 1)).toNat

end

end A015230.P11435333586511824035

/-! ## A015230.P3170228906298354084

`A016022(A135383(n+1))`
-/

namespace A015230.P3170228906298354084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016022 (A135383 (n + 1)).toNat

end

end A015230.P3170228906298354084

/-!
# A015231: Inverse of 1222nd cyclotomic polynomial.

The programs for A015231, there is no canonical definition to state claims against.
-/

/-! ## A015231.P1001676423005391694

`A014620(n)*A033999(n)`
-/

namespace A015231.P1001676423005391694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014620 n * A033999 n

end

end A015231.P1001676423005391694

/-! ## A015231.P14417921448524460759

`A014620(n)/A033999(n)^A042991(n+1)`
-/

namespace A015231.P14417921448524460759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014620 n : ℚ) / (A033999 n : ℚ) ^ (A042991 (n + 1) : ℤ)

end

end A015231.P14417921448524460759

/-!
# A015234: a(n) = (17 - 2*n)*n^2.

The programs for A015234, the canonical program `A015234.P16903287124291365172` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015234 has offset 0).

The definition of A015234 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(17-2*n)*n²` (program `A015234.P16903287124291365172`, by `A015234.P16903287124291365172.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015234.P16903287124291365172

`(17-2*n)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015234

/-- `(17-2*n)*n²` -/
def P16903287124291365172.Spec : Prop :=
  ∀ n, P16903287124291365172.a n = A015234 n

theorem P16903287124291365172.correct : P16903287124291365172.Spec := by
  intro n
  simp only [A015234]

end A015234

/-! ## A015234.P986800608808187733

`ogf((15x-8x^2-19x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015234.P986800608808187733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, -8, -19] [1, -4, 6, -4, 1] n

end

end A015234.P986800608808187733

namespace A015234

/-- `ogf((15x-8x^2-19x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P986800608808187733.Spec : Prop :=
  ∀ n, P986800608808187733.a n = A015234 n

/-- Found by the tactic `generating_function`. -/
theorem P986800608808187733.correct : P986800608808187733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015234, Nat.add_sub_cancel, A015234.P986800608808187733.a, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015234

/-! ## A015234.P16719756837629274094

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=15, a(2)=52, a(3)=99`
-/

namespace A015234.P16719756837629274094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 15, 52, 99] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015234.P16719756837629274094

namespace A015234

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P16719756837629274094.Spec : Prop :=
  ∀ n, P16719756837629274094.a n = A015234 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16719756837629274094.correct : P16719756837629274094.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015234, Nat.add_sub_cancel, A015234.P16719756837629274094.a, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015234, Nat.add_sub_cancel, A015234.P16719756837629274094.a, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015234

/-! ## A015234.P16139812108753758341

`(2*n)²-A015246(n)`
-/

namespace A015234.P16139812108753758341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) - A015246 n

end

end A015234.P16139812108753758341

namespace A015234

/-- `(2*n)²-A015246(n)` -/
def P16139812108753758341.Spec : Prop :=
  ∀ n, P16139812108753758341.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P16139812108753758341.correct : P16139812108753758341.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P16139812108753758341.a, A015234.P16903287124291365172.a, A015246, A015246.P8240661591410173517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P1102227349690374993

`2*n²-A015247(n)`
-/

namespace A015234.P1102227349690374993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - A015247 n

end

end A015234.P1102227349690374993

namespace A015234

/-- `2*n²-A015247(n)` -/
def P1102227349690374993.Spec : Prop :=
  ∀ n, P1102227349690374993.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P1102227349690374993.correct : P1102227349690374993.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P1102227349690374993.a, A015234.P16903287124291365172.a, A015247, A015247.P18259125441429084346.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P5486202268661340877

`(4*n)²-A015237(n)`
-/

namespace A015234.P5486202268661340877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n) ^ 2 : ℤ) - A015237 n

end

end A015234.P5486202268661340877

namespace A015234

/-- `(4*n)²-A015237(n)` -/
def P5486202268661340877.Spec : Prop :=
  ∀ n, P5486202268661340877.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P5486202268661340877.correct : P5486202268661340877.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P5486202268661340877.a, A015234.P16903287124291365172.a, A015237, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P7483976832715199038

`8*n²-A015243(n)`
-/

namespace A015234.P7483976832715199038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n ^ 2 : ℤ) - A015243 n

end

end A015234.P7483976832715199038

namespace A015234

/-- `8*n²-A015243(n)` -/
def P7483976832715199038.Spec : Prop :=
  ∀ n, P7483976832715199038.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P7483976832715199038.correct : P7483976832715199038.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P7483976832715199038.a, A015234.P16903287124291365172.a, A015243, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P14826558592519322954

`12*n²-A015240(n)`
-/

namespace A015234.P14826558592519322954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n ^ 2 : ℤ) - A015240 n

end

end A015234.P14826558592519322954

namespace A015234

/-- `12*n²-A015240(n)` -/
def P14826558592519322954.Spec : Prop :=
  ∀ n, P14826558592519322954.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P14826558592519322954.correct : P14826558592519322954.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P14826558592519322954.a, A015234.P16903287124291365172.a, A015240, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P4442621426851781854

`A033583(n)-A015242(n)`
-/

namespace A015234.P4442621426851781854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n - A015242 n

end

end A015234.P4442621426851781854

namespace A015234

/-- `A033583(n)-A015242(n)` -/
def P4442621426851781854.Spec : Prop :=
  ∀ n, P4442621426851781854.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P4442621426851781854.correct : P4442621426851781854.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P4442621426851781854.a, A015234.P16903287124291365172.a, A015242, A015242.P7436242333656927061.a, A033583, A033583.P12285480609414282410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P943514674054754044

`A033581(n)-A015245(n)`
-/

namespace A015234.P943514674054754044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n - A015245 n

end

end A015234.P943514674054754044

namespace A015234

/-- `A033581(n)-A015245(n)` -/
def P943514674054754044.Spec : Prop :=
  ∀ n, P943514674054754044.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P943514674054754044.correct : P943514674054754044.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P943514674054754044.a, A015234.P16903287124291365172.a, A015245, A015245.P18268065709349994577.a, A033581, A033581.P13583599227635646969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P11483780047661652651

`A144555(n)-A015238(n)`
-/

namespace A015234.P11483780047661652651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144555 n - A015238 n

end

end A015234.P11483780047661652651

namespace A015234

/-- `A144555(n)-A015238(n)` -/
def P11483780047661652651.Spec : Prop :=
  ∀ n, P11483780047661652651.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P11483780047661652651.correct : P11483780047661652651.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P11483780047661652651.a, A015234.P16903287124291365172.a, A015238, A015238.P18123639342462093912.a, A144555, A144555.P7867283677367482726.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P17872781097707849713

`A244630(n)-A033431(n)`
-/

namespace A015234.P17872781097707849713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244630 n - A033431 n

end

end A015234.P17872781097707849713

namespace A015234

/-- `A244630(n)-A033431(n)` -/
def P17872781097707849713.Spec : Prop :=
  ∀ n, P17872781097707849713.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P17872781097707849713.correct : P17872781097707849713.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P17872781097707849713.a, A015234.P16903287124291365172.a, A033431, A033431.P14261726496554658204.a, A244630, A244630.P17246717711598176874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P11768577121875426576

`A195321(n)-A099721(n)`
-/

namespace A015234.P11768577121875426576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195321 n - A099721 n

end

end A015234.P11768577121875426576

namespace A015234

/-- `A195321(n)-A099721(n)` -/
def P11768577121875426576.Spec : Prop :=
  ∀ n, P11768577121875426576.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P11768577121875426576.correct : P11768577121875426576.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P11768577121875426576.a, A015234.P16903287124291365172.a, A099721, A099721.P13421266014638133477.a, A195321, A195321.P9690014683711486293.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P17627494136737420855

`A195323(n)-A163683(n)`
-/

namespace A015234.P17627494136737420855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195323 n - A163683 n

end

end A015234.P17627494136737420855

namespace A015234

/-- `A195323(n)-A163683(n)` -/
def P17627494136737420855.Spec : Prop :=
  ∀ n, P17627494136737420855.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P17627494136737420855.correct : P17627494136737420855.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P17627494136737420855.a, A015234.P16903287124291365172.a, A163683, A163683.P9077121025577207897.a, A195323, A195323.P14881551293216845039.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P13792547537270996440

`A195322(n)-A275709(n)`
-/

namespace A015234.P13792547537270996440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195322 n - A275709 n

end

end A015234.P13792547537270996440

namespace A015234

/-- `A195322(n)-A275709(n)` -/
def P13792547537270996440.Spec : Prop :=
  ∀ n, P13792547537270996440.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P13792547537270996440.correct : P13792547537270996440.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P13792547537270996440.a, A015234.P16903287124291365172.a, A195322, A195322.P14642345599838426870.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P8150444495140380322

`A244631(n)-A181617(n+1)`
-/

namespace A015234.P8150444495140380322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244631 n - A181617 (n + 1)

end

end A015234.P8150444495140380322

namespace A015234

/-- `A244631(n)-A181617(n+1)` -/
def P8150444495140380322.Spec : Prop :=
  ∀ n, P8150444495140380322.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P8150444495140380322.correct : P8150444495140380322.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P8150444495140380322.a, A015234.P16903287124291365172.a, A181617, A181617.P16189160245016811923.a, A244631, A244631.P16156651558373966406.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P17085988744875491308

`A381424(n)-A187277(n+1)`
-/

namespace A015234.P17085988744875491308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381424 n - A187277 (n + 1)

end

end A015234.P17085988744875491308

namespace A015234

/-- `A381424(n)-A187277(n+1)` -/
def P17085988744875491308.Spec : Prop :=
  ∀ n, P17085988744875491308.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P17085988744875491308.correct : P17085988744875491308.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P17085988744875491308.a, A015234.P16903287124291365172.a, A187277, A187277.P941434387435749757.a, A381424, A381424.P8520062412915218701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P16381783468802407714

`2*A033583(n)-A275709(n)`
-/

namespace A015234.P16381783468802407714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033583 n - A275709 n

end

end A015234.P16381783468802407714

namespace A015234

/-- `2*A033583(n)-A275709(n)` -/
def P16381783468802407714.Spec : Prop :=
  ∀ n, P16381783468802407714.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P16381783468802407714.correct : P16381783468802407714.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P16381783468802407714.a, A015234.P16903287124291365172.a, A033583, A033583.P12285480609414282410.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P3197048170036623417

`A244630(n)-n*A001105(n)`
-/

namespace A015234.P3197048170036623417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244630 n - (n : ℤ) * A001105 n

end

end A015234.P3197048170036623417

namespace A015234

/-- `A244630(n)-n*A001105(n)` -/
def P3197048170036623417.Spec : Prop :=
  ∀ n, P3197048170036623417.a n = A015234 n

/-- Found by the tactic `unfold_references`. -/
theorem P3197048170036623417.correct : P3197048170036623417.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P3197048170036623417.a, A015234.P16903287124291365172.a, A001105, A001105.P6098599260439307493.a, A244630, A244630.P17246717711598176874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-! ## A015234.P13056089098212458809

`A008588(n)²/2-A099721(n)`
-/

namespace A015234.P13056089098212458809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008588 n ^ 2 : ℚ) / 2 - (A099721 n : ℚ)

end

end A015234.P13056089098212458809

namespace A015234

/-- `A008588(n)²/2-A099721(n)` -/
def P13056089098212458809.Spec : Prop :=
  ∀ n, P13056089098212458809.a n = (A015234 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13056089098212458809.correct : P13056089098212458809.Spec := by
  intro n
  simp only [A015234, Nat.add_sub_cancel, A015234.P13056089098212458809.a, A015234.P16903287124291365172.a, A008588, A008588.P12386450284809463491.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015234

/-!
# A015237: a(n) = (2*n - 1)*n^2.

The programs for A015237, the canonical program `A015237.P2392393478135424708` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015237 has offset 0).

The definition of A015237 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-1)*n²` (program `A015237.P2392393478135424708`, by `A015237.P2392393478135424708.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015237.P2392393478135424708

`(2*n-1)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015237

/-- `(2*n-1)*n²` -/
def P2392393478135424708.Spec : Prop :=
  ∀ n, P2392393478135424708.a n = A015237 n

theorem P2392393478135424708.correct : P2392393478135424708.Spec := by
  intro n
  simp only [A015237]

end A015237

/-! ## A015237.P15876122995402798520

`ogf((x+8x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015237.P15876122995402798520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8, 3] [1, -4, 6, -4, 1] n

end

end A015237.P15876122995402798520

namespace A015237

/-- `ogf((x+8x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P15876122995402798520.Spec : Prop :=
  ∀ n, P15876122995402798520.a n = A015237 n

/-- Found by the tactic `generating_function`. -/
theorem P15876122995402798520.correct : P15876122995402798520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015237, Nat.add_sub_cancel, A015237.P15876122995402798520.a, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015237

/-! ## A015237.P15453506281053667575

`3*a(n-1)-3*a(n-2)+a(n-3)+12` with `a(0)=0, a(1)=1, a(2)=12`
-/

namespace A015237.P15453506281053667575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 12] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + 12

end

end A015237.P15453506281053667575

namespace A015237

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+12` -/
def P15453506281053667575.Spec : Prop :=
  ∀ n, P15453506281053667575.a n = A015237 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15453506281053667575.correct : P15453506281053667575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A015237, Nat.add_sub_cancel, A015237.P15453506281053667575.a, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A015237, Nat.add_sub_cancel, A015237.P15453506281053667575.a, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015237

/-! ## A015237.P10740215798041372671

`A000578(n)+A045991(n)`
-/

namespace A015237.P10740215798041372671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n + A045991 n

end

end A015237.P10740215798041372671

namespace A015237

/-- `A000578(n)+A045991(n)` -/
def P10740215798041372671.Spec : Prop :=
  ∀ n, P10740215798041372671.a n = A015237 n

/-- Found by the tactic `unfold_references`. -/
theorem P10740215798041372671.correct : P10740215798041372671.Spec := by
  intro n
  simp only [A015237, Nat.add_sub_cancel, A015237.P10740215798041372671.a, A015237.P2392393478135424708.a, A000578, A000578.P12162961755414704816.a, A045991, A045991.P16915764248010155243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015237

/-! ## A015237.P4302539799409849185

`∑{#}[n-1, n*(4*#+1)]`
-/

namespace A015237.P4302539799409849185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * (4 * k + 1)

end

end A015237.P4302539799409849185

namespace A015237

/-- `∑{#}[n-1, n*(4*#+1)]` -/
def P4302539799409849185.Spec : Prop :=
  ∀ n, (P4302539799409849185.a n : ℤ) = A015237 n

end A015237

/-! ## A015237.P13421585264271015569

`C(2*n, 2)*n`
-/

namespace A015237.P13421585264271015569
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2 * n

end

end A015237.P13421585264271015569

namespace A015237

/-- `C(2*n, 2)*n` -/
def P13421585264271015569.Spec : Prop :=
  ∀ n, (P13421585264271015569.a n : ℤ) = A015237 n

/-- Found by the tactic `unfold_references`. -/
theorem P13421585264271015569.correct : P13421585264271015569.Spec := by
  intro n
  simp only [A015237, Nat.add_sub_cancel, A015237.P13421585264271015569.a, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015237

/-! ## A015237.P7228214095603119244

`lcm(n-1+n, n²)`
-/

namespace A015237.P7228214095603119244
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1 + (n : ℤ)) (n ^ 2 : ℤ)

end

end A015237.P7228214095603119244

namespace A015237

/-- `lcm(n-1+n, n²)` -/
def P7228214095603119244.Spec : Prop :=
  ∀ n, (P7228214095603119244.a n : ℤ) = A015237 n

end A015237

/-! ## A015237.P504669430049531344

`n^4-lcm(n, n-1)²`
-/

namespace A015237.P504669430049531344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℤ) - (Int.lcm (n : ℤ) ((n : ℤ) - 1) ^ 2 : ℤ)

end

end A015237.P504669430049531344

namespace A015237

/-- `n^4-lcm(n, n-1)²` -/
def P504669430049531344.Spec : Prop :=
  ∀ n, P504669430049531344.a n = A015237 n

end A015237

/-! ## A015237.P6638737383842671591

`abs(n²*or(1, -(2*n)))`
-/

namespace A015237.P6638737383842671591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) * Int.lor 1 (-(2 * n : ℤ))|

end

end A015237.P6638737383842671591

namespace A015237

/-- `abs(n²*or(1, -(2*n)))` -/
def P6638737383842671591.Spec : Prop :=
  ∀ n, P6638737383842671591.a n = A015237 n

end A015237

/-! ## A015237.P16129589690187604187

`-(n²*or(1, -(2*n)))`
-/

namespace A015237.P16129589690187604187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n ^ 2 : ℤ) * Int.lor 1 (-(2 * n : ℤ)))

end

end A015237.P16129589690187604187

namespace A015237

/-- `-(n²*or(1, -(2*n)))` -/
def P16129589690187604187.Spec : Prop :=
  ∀ n, P16129589690187604187.a n = A015237 n

end A015237

/-! ## A015237.P12554230715477539653

`abs(n²*xor(1, -(2*n)))`
-/

namespace A015237.P12554230715477539653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) * Int.xor 1 (-(2 * n : ℤ))|

end

end A015237.P12554230715477539653

namespace A015237

/-- `abs(n²*xor(1, -(2*n)))` -/
def P12554230715477539653.Spec : Prop :=
  ∀ n, P12554230715477539653.a n = A015237 n

end A015237

/-! ## A015237.P5026918529930076641

`-(n²*xor(1, -(2*n)))`
-/

namespace A015237.P5026918529930076641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n ^ 2 : ℤ) * Int.xor 1 (-(2 * n : ℤ)))

end

end A015237.P5026918529930076641

namespace A015237

/-- `-(n²*xor(1, -(2*n)))` -/
def P5026918529930076641.Spec : Prop :=
  ∀ n, P5026918529930076641.a n = A015237 n

end A015237

/-! ## A015237.P9444892389369175313

`n*∑[a(n-1)+4]` with `a(0)=0, a(1)=1`
-/

namespace A015237.P9444892389369175313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015237.P9444892389369175313

namespace A015237

/-- `n*∑[a(n-1)+4]` -/
def P9444892389369175313.Spec : Prop :=
  ∀ n, (P9444892389369175313.a n : ℤ) = A015237 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9444892389369175313.correct : P9444892389369175313.Spec := by
  sequence_tactic Tactics.keepers_merged [A015237] [A015237.P9444892389369175313.f1, A015237.P9444892389369175313.a, A015237.P2392393478135424708.a] []

end A015237

/-! ## A015237.P5405388180783355364

`∑[∑[ogf((x+8x^2+3x^3)/(1-2x+x^2))]]`
-/

namespace A015237.P5405388180783355364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8, 3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015237.P5405388180783355364

namespace A015237

/-- `∑[∑[ogf((x+8x^2+3x^3)/(1-2x+x^2))]]` -/
def P5405388180783355364.Spec : Prop :=
  ∀ n, P5405388180783355364.a n = A015237 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5405388180783355364.correct : P5405388180783355364.Spec := by
  sequence_tactic Tactics.keepers_merged [A015237] [A015237.P5405388180783355364.f2, A015237.P5405388180783355364.f1, A015237.P5405388180783355364.a, A015237.P2392393478135424708.a] []

end A015237

/-! ## A015237.P5700834831408623698

`n*(3-∑[a(n-1)-4])` with `a(0)=3`
-/

namespace A015237.P5700834831408623698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (3 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015237.P5700834831408623698

namespace A015237

/-- `n*(3-∑[a(n-1)-4])` -/
def P5700834831408623698.Spec : Prop :=
  ∀ n, P5700834831408623698.a n = A015237 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5700834831408623698.correct : P5700834831408623698.Spec := by
  sequence_tactic Tactics.keepers_merged [A015237] [A015237.P5700834831408623698.f1, A015237.P5700834831408623698.a, A015237.P2392393478135424708.a] []

end A015237

/-! ## A015237.P1722919828908020404

`lcm(1-2*n, n*2*n)/2`
-/

namespace A015237.P1722919828908020404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (1 - (2 * n : ℤ)) (n * (2 * n) : ℤ) : ℚ) / 2

end

end A015237.P1722919828908020404

namespace A015237

/-- `lcm(1-2*n, n*2*n)/2` -/
def P1722919828908020404.Spec : Prop :=
  ∀ n, P1722919828908020404.a n = (A015237 n : ℚ)

end A015237

/-! ## A015237.P3956738766313159970

`lcm(2, (2*n+1)*n*(n-1))+n`
-/

namespace A015237.P3956738766313159970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((2 * n + 1 : ℤ) * ((n : ℤ) * ((n : ℤ) - 1))) + n

end

end A015237.P3956738766313159970

namespace A015237

/-- `lcm(2, (2*n+1)*n*(n-1))+n` -/
def P3956738766313159970.Spec : Prop :=
  ∀ n, (P3956738766313159970.a n : ℤ) = A015237 n

end A015237

/-! ## A015237.P9248517696927796522

`n*n*((a(n-1)+2)%n+n)` with `a(0)=0`
-/

namespace A015237.P9248517696927796522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n * n * ((a (n - 1) + 2) % n + n)

end

end A015237.P9248517696927796522

namespace A015237

/-- `n*n*((a(n-1)+2)%n+n)` -/
def P9248517696927796522.Spec : Prop :=
  ∀ n, (P9248517696927796522.a n : ℤ) = A015237 n

end A015237

/-! ## A015237.P7457549639233347713

`n*n*(gcd(n-1, a(n-1))+n)` with `a(0)=0`
-/

namespace A015237.P7457549639233347713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n * n * (Int.gcd ((n : ℤ) - 1) (a (n - 1) : ℤ) + n)

end

end A015237.P7457549639233347713

namespace A015237

/-- `n*n*(gcd(n-1, a(n-1))+n)` -/
def P7457549639233347713.Spec : Prop :=
  ∀ n, (P7457549639233347713.a n : ℤ) = A015237 n

end A015237

/-! ## A015237.P3021688985411395830

`(2*n+1)*(n-1)*gcd(n, 2*n)+n`
-/

namespace A015237.P3021688985411395830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (((n : ℤ) - 1) * (Nat.gcd n (2 * n) : ℤ)) + (n : ℤ)

end

end A015237.P3021688985411395830

namespace A015237

/-- `(2*n+1)*(n-1)*gcd(n, 2*n)+n` -/
def P3021688985411395830.Spec : Prop :=
  ∀ n, P3021688985411395830.a n = A015237 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P3021688985411395830.correct : P3021688985411395830.Spec := by
  intro n
  simp only [A015237, Nat.add_sub_cancel, A015237.P3021688985411395830.a, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A015237

/-!
# A015238: a(n) = (2*n - 3)n^2.

The programs for A015238, the canonical program `A015238.P18123639342462093912` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015238 has offset 0).

The definition of A015238 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-3)*n²` (program `A015238.P18123639342462093912`, by `A015238.P18123639342462093912.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015238.P18123639342462093912

`(2*n-3)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015238

/-- `(2*n-3)*n²` -/
def P18123639342462093912.Spec : Prop :=
  ∀ n, P18123639342462093912.a n = A015238 n

theorem P18123639342462093912.correct : P18123639342462093912.Spec := by
  intro n
  simp only [A015238]

end A015238

/-! ## A015238.P12370094503818087055

`ogf((-x+8x^2+5x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015238.P12370094503818087055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 8, 5] [1, -4, 6, -4, 1] n

end

end A015238.P12370094503818087055

namespace A015238

/-- `ogf((-x+8x^2+5x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12370094503818087055.Spec : Prop :=
  ∀ n, P12370094503818087055.a n = A015238 n

/-- Found by the tactic `generating_function`. -/
theorem P12370094503818087055.correct : P12370094503818087055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015238, Nat.add_sub_cancel, A015238.P12370094503818087055.a, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015238

/-! ## A015238.P2918527727067103115

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-1, a(2)=4, a(3)=27`
-/

namespace A015238.P2918527727067103115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 4, 27] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015238.P2918527727067103115

namespace A015238

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2918527727067103115.Spec : Prop :=
  ∀ n, P2918527727067103115.a n = A015238 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2918527727067103115.correct : P2918527727067103115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015238, Nat.add_sub_cancel, A015238.P2918527727067103115.a, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015238, Nat.add_sub_cancel, A015238.P2918527727067103115.a, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015238

/-! ## A015238.P15322172498881244947

`Δ[C((1-n)², 2)]-n`
-/

namespace A015238.P15322172498881244947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((1 - (n : ℤ)) ^ 2).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)

end

end A015238.P15322172498881244947

namespace A015238

/-- `Δ[C((1-n)², 2)]-n` -/
def P15322172498881244947.Spec : Prop :=
  ∀ n, P15322172498881244947.a n = A015238 n

end A015238

/-! ## A015238.P3069705459087702138

`(n-1)*C(2*n, 2)-n`
-/

namespace A015238.P3069705459087702138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.choose (2 * n) 2 : ℤ) - (n : ℤ)

end

end A015238.P3069705459087702138

namespace A015238

/-- `(n-1)*C(2*n, 2)-n` -/
def P3069705459087702138.Spec : Prop :=
  ∀ n, P3069705459087702138.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P3069705459087702138.correct : P3069705459087702138.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P3069705459087702138.a, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P16235283704562587789

`n*∑[a(n-1)+4]` with `a(0)=0, a(1)=-1`
-/

namespace A015238.P16235283704562587789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015238.P16235283704562587789

namespace A015238

/-- `n*∑[a(n-1)+4]` -/
def P16235283704562587789.Spec : Prop :=
  ∀ n, P16235283704562587789.a n = A015238 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16235283704562587789.correct : P16235283704562587789.Spec := by
  sequence_tactic Tactics.keepers_merged [A015238] [A015238.P16235283704562587789.f1, A015238.P16235283704562587789.a, A015238.P18123639342462093912.a] []

end A015238

/-! ## A015238.P6603916088198084478

`n*(5-∑[a(n-1)-4])` with `a(0)=5`
-/

namespace A015238.P6603916088198084478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (5 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015238.P6603916088198084478

namespace A015238

/-- `n*(5-∑[a(n-1)-4])` -/
def P6603916088198084478.Spec : Prop :=
  ∀ n, P6603916088198084478.a n = A015238 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6603916088198084478.correct : P6603916088198084478.Spec := by
  sequence_tactic Tactics.keepers_merged [A015238] [A015238.P6603916088198084478.f1, A015238.P6603916088198084478.a, A015238.P18123639342462093912.a] []

end A015238

/-! ## A015238.P13968316616770948032

`lcm(1-2*n, n*(n-1))-n`
-/

namespace A015238.P13968316616770948032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (1 - (2 * n : ℤ)) ((n : ℤ) * ((n : ℤ) - 1)) : ℤ) - (n : ℤ)

end

end A015238.P13968316616770948032

namespace A015238

/-- `lcm(1-2*n, n*(n-1))-n` -/
def P13968316616770948032.Spec : Prop :=
  ∀ n, P13968316616770948032.a n = A015238 n

end A015238

/-! ## A015238.P11423283145148032987

`(n-1)*(2*n+1)*(n-1)-gcd(n, n+1)`
-/

namespace A015238.P11423283145148032987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((2 * n + 1 : ℤ) * ((n : ℤ) - 1)) - (Nat.gcd n (n + 1) : ℤ)

end

end A015238.P11423283145148032987

namespace A015238

/-- `(n-1)*(2*n+1)*(n-1)-gcd(n, n+1)` -/
def P11423283145148032987.Spec : Prop :=
  ∀ n, P11423283145148032987.a n = A015238 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P11423283145148032987.correct : P11423283145148032987.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P11423283145148032987.a, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A015238

/-! ## A015238.P15446350543576383671

`(n-1)*(2*n+1)*(n-1)-and(1, 2*n+1)`
-/

namespace A015238.P15446350543576383671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((2 * n + 1 : ℤ) * ((n : ℤ) - 1)) - (Nat.land 1 (2 * n + 1) : ℤ)

end

end A015238.P15446350543576383671

namespace A015238

/-- `(n-1)*(2*n+1)*(n-1)-and(1, 2*n+1)` -/
def P15446350543576383671.Spec : Prop :=
  ∀ n, P15446350543576383671.a n = A015238 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P15446350543576383671.correct : P15446350543576383671.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P15446350543576383671.a, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A015238

/-! ## A015238.P10788125553897443740

`A152064(n)-5`
-/

namespace A015238.P10788125553897443740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152064 n - 5

end

end A015238.P10788125553897443740

namespace A015238

/-- `A152064(n)-5` -/
def P10788125553897443740.Spec : Prop :=
  ∀ n, P10788125553897443740.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P10788125553897443740.correct : P10788125553897443740.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P10788125553897443740.a, A015238.P18123639342462093912.a, A152064, A152064.P7157481000966837633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P14478708114241645596

`floor(A141530(n)/2)`
-/

namespace A015238.P14478708114241645596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A141530 n : ℚ) / 2⌋

end

end A015238.P14478708114241645596

namespace A015238

/-- `floor(A141530(n)/2)` -/
def P14478708114241645596.Spec : Prop :=
  ∀ n, P14478708114241645596.a n = A015238 n

end A015238

/-! ## A015238.P12206585290908383751

`A212133(n)-2*n`
-/

namespace A015238.P12206585290908383751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - (2 * n : ℤ)

end

end A015238.P12206585290908383751

namespace A015238

/-- `A212133(n)-2*n` -/
def P12206585290908383751.Spec : Prop :=
  ∀ n, P12206585290908383751.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P12206585290908383751.correct : P12206585290908383751.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P12206585290908383751.a, A015238.P18123639342462093912.a, A212133, A212133.P14369258408973180320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P2179423535891923151

`A015240(n)+2*n²`
-/

namespace A015238.P2179423535891923151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015240 n + (2 * n ^ 2 : ℤ)

end

end A015238.P2179423535891923151

namespace A015238

/-- `A015240(n)+2*n²` -/
def P2179423535891923151.Spec : Prop :=
  ∀ n, P2179423535891923151.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P2179423535891923151.correct : P2179423535891923151.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P2179423535891923151.a, A015238.P18123639342462093912.a, A015240, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P7271587545053570841

`A015242(n)+(2*n)²`
-/

namespace A015238.P7271587545053570841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015242 n + ((2 * n) ^ 2 : ℤ)

end

end A015238.P7271587545053570841

namespace A015238

/-- `A015242(n)+(2*n)²` -/
def P7271587545053570841.Spec : Prop :=
  ∀ n, P7271587545053570841.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P7271587545053570841.correct : P7271587545053570841.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P7271587545053570841.a, A015238.P18123639342462093912.a, A015242, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P2632601014677165935

`A015237(n)-2*n²`
-/

namespace A015238.P2632601014677165935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - (2 * n ^ 2 : ℤ)

end

end A015238.P2632601014677165935

namespace A015238

/-- `A015237(n)-2*n²` -/
def P2632601014677165935.Spec : Prop :=
  ∀ n, P2632601014677165935.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P2632601014677165935.correct : P2632601014677165935.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P2632601014677165935.a, A015238.P18123639342462093912.a, A015237, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P6583652221011600582

`2*A045991(n)-n²`
-/

namespace A015238.P6583652221011600582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045991 n - (n ^ 2 : ℤ)

end

end A015238.P6583652221011600582

namespace A015238

/-- `2*A045991(n)-n²` -/
def P6583652221011600582.Spec : Prop :=
  ∀ n, P6583652221011600582.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P6583652221011600582.correct : P6583652221011600582.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P6583652221011600582.a, A015238.P18123639342462093912.a, A045991, A045991.P16915764248010155243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P18020505357255186699

`A099721(n)-(2*n)²`
-/

namespace A015238.P18020505357255186699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099721 n - ((2 * n) ^ 2 : ℤ)

end

end A015238.P18020505357255186699

namespace A015238

/-- `A099721(n)-(2*n)²` -/
def P18020505357255186699.Spec : Prop :=
  ∀ n, P18020505357255186699.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P18020505357255186699.correct : P18020505357255186699.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P18020505357255186699.a, A015238.P18123639342462093912.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-! ## A015238.P14678134435846710662

`A059722(n)-∑[2*n]`
-/

namespace A015238.P14678134435846710662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059722 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A015238.P14678134435846710662

namespace A015238

/-- `A059722(n)-∑[2*n]` -/
def P14678134435846710662.Spec : Prop :=
  ∀ n, P14678134435846710662.a n = A015238 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14678134435846710662.correct : P14678134435846710662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015238] [A015238.P14678134435846710662.f1, A015238.P14678134435846710662.a, A015238.P18123639342462093912.a] [A059722, A059722.P11059442351168334169.a]

end A015238

/-! ## A015238.P14661995304701482225

`(n-1)*A000384(n)-n`
-/

namespace A015238.P14661995304701482225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A000384 n - (n : ℤ)

end

end A015238.P14661995304701482225

namespace A015238

/-- `(n-1)*A000384(n)-n` -/
def P14661995304701482225.Spec : Prop :=
  ∀ n, P14661995304701482225.a n = A015238 n

/-- Found by the tactic `unfold_references`. -/
theorem P14661995304701482225.correct : P14661995304701482225.Spec := by
  intro n
  simp only [A015238, Nat.add_sub_cancel, A015238.P14661995304701482225.a, A015238.P18123639342462093912.a, A000384, A000384.P5392390561999168282.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015238

/-!
# A015239: Inverse of 1230th cyclotomic polynomial.

The programs for A015239, there is no canonical definition to state claims against.
-/

/-! ## A015239.P9466230322678873722

`(-1)^n*A014624(n)`
-/

namespace A015239.P9466230322678873722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A014624 n

end

end A015239.P9466230322678873722

/-! ## A015239.P1190208995789811385

`A014624(n)*A033999(n)`
-/

namespace A015239.P1190208995789811385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014624 n * A033999 n

end

end A015239.P1190208995789811385

/-! ## A015239.P5648537196280147532

`A015854(3*n)*(-1)^n`
-/

namespace A015239.P5648537196280147532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015854 (3 * n) * (-1) ^ n

end

end A015239.P5648537196280147532

/-! ## A015239.P15364387351762781211

`A015299(lt[A008484(n+1), A045918(n)])`
-/

namespace A015239.P15364387351762781211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008484 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015299 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015239.P15364387351762781211

/-!
# A015240: a(n) = (2*n - 5)n^2.

The programs for A015240, the canonical program `A015240.P5000654862916003814` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015240 has offset 0).

The definition of A015240 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-5)*n²` (program `A015240.P5000654862916003814`, by `A015240.P5000654862916003814.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015240.P5000654862916003814

`(2*n-5)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015240

/-- `(2*n-5)*n²` -/
def P5000654862916003814.Spec : Prop :=
  ∀ n, P5000654862916003814.a n = A015240 n

theorem P5000654862916003814.correct : P5000654862916003814.Spec := by
  intro n
  simp only [A015240]

end A015240

/-! ## A015240.P13833098830135511183

`ogf((-3x+8x^2+7x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015240.P13833098830135511183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -3, 8, 7] [1, -4, 6, -4, 1] n

end

end A015240.P13833098830135511183

namespace A015240

/-- `ogf((-3x+8x^2+7x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P13833098830135511183.Spec : Prop :=
  ∀ n, P13833098830135511183.a n = A015240 n

/-- Found by the tactic `generating_function`. -/
theorem P13833098830135511183.correct : P13833098830135511183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015240, Nat.add_sub_cancel, A015240.P13833098830135511183.a, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015240

/-! ## A015240.P17123088876752320591

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-3, a(2)=-4, a(3)=9`
-/

namespace A015240.P17123088876752320591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -3, -4, 9] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015240.P17123088876752320591

namespace A015240

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P17123088876752320591.Spec : Prop :=
  ∀ n, P17123088876752320591.a n = A015240 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17123088876752320591.correct : P17123088876752320591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015240, Nat.add_sub_cancel, A015240.P17123088876752320591.a, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015240, Nat.add_sub_cancel, A015240.P17123088876752320591.a, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015240

/-! ## A015240.P4847282934558903512

`n*∑[a(n-1)+4]` with `a(0)=0, a(1)=-3`
-/

namespace A015240.P4847282934558903512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -3] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015240.P4847282934558903512

namespace A015240

/-- `n*∑[a(n-1)+4]` -/
def P4847282934558903512.Spec : Prop :=
  ∀ n, P4847282934558903512.a n = A015240 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4847282934558903512.correct : P4847282934558903512.Spec := by
  sequence_tactic Tactics.keepers_merged [A015240] [A015240.P4847282934558903512.f1, A015240.P4847282934558903512.a, A015240.P5000654862916003814.a] []

end A015240

/-! ## A015240.P16419099292590008477

`n*(7-∑[a(n-1)-4])` with `a(0)=7`
-/

namespace A015240.P16419099292590008477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (7 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015240.P16419099292590008477

namespace A015240

/-- `n*(7-∑[a(n-1)-4])` -/
def P16419099292590008477.Spec : Prop :=
  ∀ n, P16419099292590008477.a n = A015240 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16419099292590008477.correct : P16419099292590008477.Spec := by
  sequence_tactic Tactics.keepers_merged [A015240] [A015240.P16419099292590008477.f1, A015240.P16419099292590008477.a, A015240.P5000654862916003814.a] []

end A015240

/-! ## A015240.P6628410872797279016

`(n-2)*C(2*n, 2)-2*n`
-/

namespace A015240.P6628410872797279016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * (Nat.choose (2 * n) 2 : ℤ) - (2 * n : ℤ)

end

end A015240.P6628410872797279016

namespace A015240

/-- `(n-2)*C(2*n, 2)-2*n` -/
def P6628410872797279016.Spec : Prop :=
  ∀ n, P6628410872797279016.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P6628410872797279016.correct : P6628410872797279016.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P6628410872797279016.a, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P6118198492832272372

`(n-2)*lcm(n, 1-2*n)-2*n`
-/

namespace A015240.P6118198492832272372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * (Int.lcm (n : ℤ) (1 - (2 * n : ℤ)) : ℤ) - (2 * n : ℤ)

end

end A015240.P6118198492832272372

namespace A015240

/-- `(n-2)*lcm(n, 1-2*n)-2*n` -/
def P6118198492832272372.Spec : Prop :=
  ∀ n, P6118198492832272372.a n = A015240 n

end A015240

/-! ## A015240.P13286147012975232917

`A015242(n)+2*n²`
-/

namespace A015240.P13286147012975232917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015242 n + (2 * n ^ 2 : ℤ)

end

end A015240.P13286147012975232917

namespace A015240

/-- `A015242(n)+2*n²` -/
def P13286147012975232917.Spec : Prop :=
  ∀ n, P13286147012975232917.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P13286147012975232917.correct : P13286147012975232917.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P13286147012975232917.a, A015240.P5000654862916003814.a, A015242, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P13292660626136558555

`A015243(n)+(2*n)²`
-/

namespace A015240.P13292660626136558555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015243 n + ((2 * n) ^ 2 : ℤ)

end

end A015240.P13292660626136558555

namespace A015240

/-- `A015243(n)+(2*n)²` -/
def P13292660626136558555.Spec : Prop :=
  ∀ n, P13292660626136558555.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P13292660626136558555.correct : P13292660626136558555.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P13292660626136558555.a, A015240.P5000654862916003814.a, A015243, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P2044341193554451062

`A015237(n)-(2*n)²`
-/

namespace A015240.P2044341193554451062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - ((2 * n) ^ 2 : ℤ)

end

end A015240.P2044341193554451062

namespace A015240

/-- `A015237(n)-(2*n)²` -/
def P2044341193554451062.Spec : Prop :=
  ∀ n, P2044341193554451062.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P2044341193554451062.correct : P2044341193554451062.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P2044341193554451062.a, A015240.P5000654862916003814.a, A015237, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P9267903492480492176

`A015238(n)-2*n²`
-/

namespace A015240.P9267903492480492176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015238 n - (2 * n ^ 2 : ℤ)

end

end A015240.P9267903492480492176

namespace A015240

/-- `A015238(n)-2*n²` -/
def P9267903492480492176.Spec : Prop :=
  ∀ n, P9267903492480492176.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P9267903492480492176.correct : P9267903492480492176.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P9267903492480492176.a, A015240.P5000654862916003814.a, A015238, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P7801905336580252767

`A212133(n)-∑[4*n]`
-/

namespace A015240.P7801905336580252767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A015240.P7801905336580252767

namespace A015240

/-- `A212133(n)-∑[4*n]` -/
def P7801905336580252767.Spec : Prop :=
  ∀ n, P7801905336580252767.a n = A015240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7801905336580252767.correct : P7801905336580252767.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015240] [A015240.P7801905336580252767.f1, A015240.P7801905336580252767.a, A015240.P5000654862916003814.a] [A212133, A212133.P14369258408973180320.a]

end A015240

/-! ## A015240.P11884978865830550599

`(1-n)²²-A137864(n+1)`
-/

namespace A015240.P11884978865830550599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2) ^ 2 - A137864 (n + 1)

end

end A015240.P11884978865830550599

namespace A015240

/-- `(1-n)²²-A137864(n+1)` -/
def P11884978865830550599.Spec : Prop :=
  ∀ n, P11884978865830550599.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P11884978865830550599.correct : P11884978865830550599.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P11884978865830550599.a, A015240.P5000654862916003814.a, A137864, A137864.P4137354387066839987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P17566965942668514246

`A016742(n)+A015243(n)`
-/

namespace A015240.P17566965942668514246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n + A015243 n

end

end A015240.P17566965942668514246

namespace A015240

/-- `A016742(n)+A015243(n)` -/
def P17566965942668514246.Spec : Prop :=
  ∀ n, P17566965942668514246.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P17566965942668514246.correct : P17566965942668514246.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P17566965942668514246.a, A015240.P5000654862916003814.a, A015243, A015243.P656564678258870490.a, A016742, A016742.P17821809754172938154.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P2984895689460309619

`A033581(n)+A015245(n)`
-/

namespace A015240.P2984895689460309619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + A015245 n

end

end A015240.P2984895689460309619

namespace A015240

/-- `A033581(n)+A015245(n)` -/
def P2984895689460309619.Spec : Prop :=
  ∀ n, P2984895689460309619.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P2984895689460309619.correct : P2984895689460309619.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P2984895689460309619.a, A015240.P5000654862916003814.a, A015245, A015245.P18268065709349994577.a, A033581, A033581.P13583599227635646969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P5249443535624087626

`A033583(n)+A015247(n)`
-/

namespace A015240.P5249443535624087626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n + A015247 n

end

end A015240.P5249443535624087626

namespace A015240

/-- `A033583(n)+A015247(n)` -/
def P5249443535624087626.Spec : Prop :=
  ∀ n, P5249443535624087626.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P5249443535624087626.correct : P5249443535624087626.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P5249443535624087626.a, A015240.P5000654862916003814.a, A015247, A015247.P18259125441429084346.a, A033583, A033583.P12285480609414282410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P17642135514213355987

`A139098(n)+A015246(n)`
-/

namespace A015240.P17642135514213355987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139098 n + A015246 n

end

end A015240.P17642135514213355987

namespace A015240

/-- `A139098(n)+A015246(n)` -/
def P17642135514213355987.Spec : Prop :=
  ∀ n, P17642135514213355987.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P17642135514213355987.correct : P17642135514213355987.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P17642135514213355987.a, A015240.P5000654862916003814.a, A015246, A015246.P8240661591410173517.a, A139098, A139098.P9529922579529552041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P13908087668910942354

`A275876(n)+A037235(n)`
-/

namespace A015240.P13908087668910942354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275876 n + A037235 n

end

end A015240.P13908087668910942354

namespace A015240

/-- `A275876(n)+A037235(n)` -/
def P13908087668910942354.Spec : Prop :=
  ∀ n, P13908087668910942354.a n = A015240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13908087668910942354.correct : P13908087668910942354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015240] [A015240.P13908087668910942354.a, A015240.P5000654862916003814.a] [A037235, A037235.P13056897289140002525.a, A275876, A275876.P17604970659613847979.a]

end A015240

/-! ## A015240.P3162724200089396605

`A033431(n)-A033429(n)`
-/

namespace A015240.P3162724200089396605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - A033429 n

end

end A015240.P3162724200089396605

namespace A015240

/-- `A033431(n)-A033429(n)` -/
def P3162724200089396605.Spec : Prop :=
  ∀ n, P3162724200089396605.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P3162724200089396605.correct : P3162724200089396605.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P3162724200089396605.a, A015240.P5000654862916003814.a, A033429, A033429.P6959806467874002675.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-! ## A015240.P10709270750289041032

`A059722(n)-A049451(n)`
-/

namespace A015240.P10709270750289041032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059722 n - A049451 n

end

end A015240.P10709270750289041032

namespace A015240

/-- `A059722(n)-A049451(n)` -/
def P10709270750289041032.Spec : Prop :=
  ∀ n, P10709270750289041032.a n = A015240 n

/-- Found by the tactic `unfold_references`. -/
theorem P10709270750289041032.correct : P10709270750289041032.Spec := by
  intro n
  simp only [A015240, Nat.add_sub_cancel, A015240.P10709270750289041032.a, A015240.P5000654862916003814.a, A049451, A049451.P10593396330720355076.a, A059722, A059722.P11059442351168334169.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015240

/-!
# A015241: Inverse of 1232nd cyclotomic polynomial.

The programs for A015241, there is no canonical definition to state claims against.
-/

/-! ## A015241.P5741472740870174741

`A014625(A026741(n))`
-/

namespace A015241.P5741472740870174741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014625 (A026741 n).toNat

end

end A015241.P5741472740870174741

/-! ## A015241.P6116577613522526459

`A014024(A326292(n-(row(n)-1)))²*A014025(n)`
-/

namespace A015241.P6116577613522526459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014024 (A326292 ((n : ℤ) - ((SequenceMachineLib.triRow n : ℤ) - 1)).toNat).toNat ^ 2 * A014025 n

end

end A015241.P6116577613522526459

/-! ## A015241.P3046161839287598145

`A014024(A326292(n-floor(n/10)%10))²*A014025(n)`
-/

namespace A015241.P3046161839287598145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014024 (A326292 ((n : ℤ) - Int.tmod ⌊(n : ℚ) / 10⌋ 10).toNat).toNat ^ 2 * A014025 n

end

end A015241.P3046161839287598145

/-! ## A015241.P16103887565825481209

`A014024(A326292(n-col(n)))²*A014025(n)`
-/

namespace A015241.P16103887565825481209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014024 (A326292 (n - SequenceMachineLib.triCol n)).toNat ^ 2 * A014025 n

end

end A015241.P16103887565825481209

/-! ## A015241.P351419432514279039

`A014024(A326292(and(n, -2)))²*A014025(n)`
-/

namespace A015241.P351419432514279039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014024 (A326292 (Int.land (n : ℤ) (-2)).toNat).toNat ^ 2 * A014025 n

end

end A015241.P351419432514279039

/-! ## A015241.P14581995905288052754

`A014024(A326292(n))²*A014025(n)`
-/

namespace A015241.P14581995905288052754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014024 (A326292 n).toNat ^ 2 * A014025 n

end

end A015241.P14581995905288052754

/-!
# A015242: a(n) = (2*n - 7)*n^2.

The programs for A015242, the canonical program `A015242.P7436242333656927061` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015242 has offset 0).

The definition of A015242 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-7)*n²` (program `A015242.P7436242333656927061`, by `A015242.P7436242333656927061.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015242.P7436242333656927061

`(2*n-7)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015242

/-- `(2*n-7)*n²` -/
def P7436242333656927061.Spec : Prop :=
  ∀ n, P7436242333656927061.a n = A015242 n

theorem P7436242333656927061.correct : P7436242333656927061.Spec := by
  intro n
  simp only [A015242]

end A015242

/-! ## A015242.P14136406931886113463

`ogf((-5x+8x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015242.P14136406931886113463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -5, 8, 9] [1, -4, 6, -4, 1] n

end

end A015242.P14136406931886113463

namespace A015242

/-- `ogf((-5x+8x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P14136406931886113463.Spec : Prop :=
  ∀ n, P14136406931886113463.a n = A015242 n

/-- Found by the tactic `generating_function`. -/
theorem P14136406931886113463.correct : P14136406931886113463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015242, Nat.add_sub_cancel, A015242.P14136406931886113463.a, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015242

/-! ## A015242.P5026648679496408978

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-5, a(2)=-12, a(3)=-9`
-/

namespace A015242.P5026648679496408978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -5, -12, -9] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015242.P5026648679496408978

namespace A015242

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5026648679496408978.Spec : Prop :=
  ∀ n, P5026648679496408978.a n = A015242 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5026648679496408978.correct : P5026648679496408978.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015242, Nat.add_sub_cancel, A015242.P5026648679496408978.a, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015242, Nat.add_sub_cancel, A015242.P5026648679496408978.a, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015242

/-! ## A015242.P4370199006371727013

`n*∑[a(n-1)+4]` with `a(0)=0, a(1)=-5`
-/

namespace A015242.P4370199006371727013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -5] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015242.P4370199006371727013

namespace A015242

/-- `n*∑[a(n-1)+4]` -/
def P4370199006371727013.Spec : Prop :=
  ∀ n, P4370199006371727013.a n = A015242 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4370199006371727013.correct : P4370199006371727013.Spec := by
  sequence_tactic Tactics.keepers_merged [A015242] [A015242.P4370199006371727013.f1, A015242.P4370199006371727013.a, A015242.P7436242333656927061.a] []

end A015242

/-! ## A015242.P138162436498967596

`n*(1-∑[a(n-1)-4])` with `a(0)=1, a(1)=5`
-/

namespace A015242.P138162436498967596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A015242.P138162436498967596

namespace A015242

/-- `n*(1-∑[a(n-1)-4])` -/
def P138162436498967596.Spec : Prop :=
  ∀ n, P138162436498967596.a n = A015242 n

/-- Found by the tactic `keepers_merged`. -/
theorem P138162436498967596.correct : P138162436498967596.Spec := by
  sequence_tactic Tactics.keepers_merged [A015242] [A015242.P138162436498967596.f1, A015242.P138162436498967596.a, A015242.P7436242333656927061.a] []

end A015242

/-! ## A015242.P16617139016941262622

`(n-3)*C(2*n, 2)-3*n`
-/

namespace A015242.P16617139016941262622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3) * (Nat.choose (2 * n) 2 : ℤ) - (3 * n : ℤ)

end

end A015242.P16617139016941262622

namespace A015242

/-- `(n-3)*C(2*n, 2)-3*n` -/
def P16617139016941262622.Spec : Prop :=
  ∀ n, P16617139016941262622.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P16617139016941262622.correct : P16617139016941262622.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P16617139016941262622.a, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P10707409392800386422

`A015243(n)+2*n²`
-/

namespace A015242.P10707409392800386422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015243 n + (2 * n ^ 2 : ℤ)

end

end A015242.P10707409392800386422

namespace A015242

/-- `A015243(n)+2*n²` -/
def P10707409392800386422.Spec : Prop :=
  ∀ n, P10707409392800386422.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P10707409392800386422.correct : P10707409392800386422.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P10707409392800386422.a, A015242.P7436242333656927061.a, A015243, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P3896472909945449248

`A015245(n)+(2*n)²`
-/

namespace A015242.P3896472909945449248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015245 n + ((2 * n) ^ 2 : ℤ)

end

end A015242.P3896472909945449248

namespace A015242

/-- `A015245(n)+(2*n)²` -/
def P3896472909945449248.Spec : Prop :=
  ∀ n, P3896472909945449248.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P3896472909945449248.correct : P3896472909945449248.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P3896472909945449248.a, A015242.P7436242333656927061.a, A015245, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P11766552935562425309

`A015238(n)-(2*n)²`
-/

namespace A015242.P11766552935562425309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015238 n - ((2 * n) ^ 2 : ℤ)

end

end A015242.P11766552935562425309

namespace A015242

/-- `A015238(n)-(2*n)²` -/
def P11766552935562425309.Spec : Prop :=
  ∀ n, P11766552935562425309.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P11766552935562425309.correct : P11766552935562425309.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P11766552935562425309.a, A015242.P7436242333656927061.a, A015238, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P17500228758872151286

`A015240(n)-2*n²`
-/

namespace A015242.P17500228758872151286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015240 n - (2 * n ^ 2 : ℤ)

end

end A015242.P17500228758872151286

namespace A015242

/-- `A015240(n)-2*n²` -/
def P17500228758872151286.Spec : Prop :=
  ∀ n, P17500228758872151286.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P17500228758872151286.correct : P17500228758872151286.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P17500228758872151286.a, A015242.P7436242333656927061.a, A015240, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P17946329396853307070

`A015237(n)-6*n²`
-/

namespace A015242.P17946329396853307070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - (6 * n ^ 2 : ℤ)

end

end A015242.P17946329396853307070

namespace A015242

/-- `A015237(n)-6*n²` -/
def P17946329396853307070.Spec : Prop :=
  ∀ n, P17946329396853307070.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P17946329396853307070.correct : P17946329396853307070.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P17946329396853307070.a, A015242.P7436242333656927061.a, A015237, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P3997221905892466488

`A033431(n)-7*n²`
-/

namespace A015242.P3997221905892466488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - (7 * n ^ 2 : ℤ)

end

end A015242.P3997221905892466488

namespace A015242

/-- `A033431(n)-7*n²` -/
def P3997221905892466488.Spec : Prop :=
  ∀ n, P3997221905892466488.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P3997221905892466488.correct : P3997221905892466488.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P3997221905892466488.a, A015242.P7436242333656927061.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P14709412961360585491

`A275709(n)-10*n²`
-/

namespace A015242.P14709412961360585491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275709 n - (10 * n ^ 2 : ℤ)

end

end A015242.P14709412961360585491

namespace A015242

/-- `A275709(n)-10*n²` -/
def P14709412961360585491.Spec : Prop :=
  ∀ n, P14709412961360585491.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P14709412961360585491.correct : P14709412961360585491.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P14709412961360585491.a, A015242.P7436242333656927061.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P3175230294843106150

`A016742(n)+A015245(n)`
-/

namespace A015242.P3175230294843106150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n + A015245 n

end

end A015242.P3175230294843106150

namespace A015242

/-- `A016742(n)+A015245(n)` -/
def P3175230294843106150.Spec : Prop :=
  ∀ n, P3175230294843106150.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P3175230294843106150.correct : P3175230294843106150.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P3175230294843106150.a, A015242.P7436242333656927061.a, A015245, A015245.P18268065709349994577.a, A016742, A016742.P17821809754172938154.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P12567789673199089872

`A033581(n)+A015246(n)`
-/

namespace A015242.P12567789673199089872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + A015246 n

end

end A015242.P12567789673199089872

namespace A015242

/-- `A033581(n)+A015246(n)` -/
def P12567789673199089872.Spec : Prop :=
  ∀ n, P12567789673199089872.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P12567789673199089872.correct : P12567789673199089872.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P12567789673199089872.a, A015242.P7436242333656927061.a, A015246, A015246.P8240661591410173517.a, A033581, A033581.P13583599227635646969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P16091012859180366332

`A139098(n)+A015247(n)`
-/

namespace A015242.P16091012859180366332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139098 n + A015247 n

end

end A015242.P16091012859180366332

namespace A015242

/-- `A139098(n)+A015247(n)` -/
def P16091012859180366332.Spec : Prop :=
  ∀ n, P16091012859180366332.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P16091012859180366332.correct : P16091012859180366332.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P16091012859180366332.a, A015242.P7436242333656927061.a, A015247, A015247.P18259125441429084346.a, A139098, A139098.P9529922579529552041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P5617690623665296505

`A033583(n)-A015234(n)`
-/

namespace A015242.P5617690623665296505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n - A015234 n

end

end A015242.P5617690623665296505

namespace A015242

/-- `A033583(n)-A015234(n)` -/
def P5617690623665296505.Spec : Prop :=
  ∀ n, P5617690623665296505.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P5617690623665296505.correct : P5617690623665296505.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P5617690623665296505.a, A015242.P7436242333656927061.a, A015234, A015234.P16903287124291365172.a, A033583, A033583.P12285480609414282410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P9691765130070779581

`A061317(n)-A092277(n)`
-/

namespace A015242.P9691765130070779581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061317 n - A092277 n

end

end A015242.P9691765130070779581

namespace A015242

/-- `A061317(n)-A092277(n)` -/
def P9691765130070779581.Spec : Prop :=
  ∀ n, P9691765130070779581.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P9691765130070779581.correct : P9691765130070779581.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P9691765130070779581.a, A015242.P7436242333656927061.a, A061317, A061317.P8488168899613189018.a, A092277, A092277.P17700678065174571920.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-! ## A015242.P10750615836654273992

`A135713(n)-A022277(n)`
-/

namespace A015242.P10750615836654273992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135713 n - A022277 n

end

end A015242.P10750615836654273992

namespace A015242

/-- `A135713(n)-A022277(n)` -/
def P10750615836654273992.Spec : Prop :=
  ∀ n, P10750615836654273992.a n = A015242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10750615836654273992.correct : P10750615836654273992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015242] [A015242.P10750615836654273992.a, A015242.P7436242333656927061.a] [A022277, A022277.P4963988917551077895.a, A135713, A135713.P9407596548467234547.a]

end A015242

/-! ## A015242.P10787415979608657277

`A212133(n)-A002943(n)`
-/

namespace A015242.P10787415979608657277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - A002943 n

end

end A015242.P10787415979608657277

namespace A015242

/-- `A212133(n)-A002943(n)` -/
def P10787415979608657277.Spec : Prop :=
  ∀ n, P10787415979608657277.a n = A015242 n

/-- Found by the tactic `unfold_references`. -/
theorem P10787415979608657277.correct : P10787415979608657277.Spec := by
  intro n
  simp only [A015242, Nat.add_sub_cancel, A015242.P10787415979608657277.a, A015242.P7436242333656927061.a, A002943, A002943.P6554007946647441496.a, A212133, A212133.P14369258408973180320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015242

/-!
# A015243: a(n) = (2*n - 9)*n^2.

The programs for A015243, the canonical program `A015243.P656564678258870490` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015243 has offset 0).

The definition of A015243 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-9)*n²` (program `A015243.P656564678258870490`, by `A015243.P656564678258870490.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015243.P656564678258870490

`(2*n-9)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015243

/-- `(2*n-9)*n²` -/
def P656564678258870490.Spec : Prop :=
  ∀ n, P656564678258870490.a n = A015243 n

theorem P656564678258870490.correct : P656564678258870490.Spec := by
  intro n
  simp only [A015243]

end A015243

/-! ## A015243.P9485848730245988689

`ogf((-7x+8x^2+11x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015243.P9485848730245988689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -7, 8, 11] [1, -4, 6, -4, 1] n

end

end A015243.P9485848730245988689

namespace A015243

/-- `ogf((-7x+8x^2+11x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P9485848730245988689.Spec : Prop :=
  ∀ n, P9485848730245988689.a n = A015243 n

/-- Found by the tactic `generating_function`. -/
theorem P9485848730245988689.correct : P9485848730245988689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015243, Nat.add_sub_cancel, A015243.P9485848730245988689.a, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015243

/-! ## A015243.P12759793920870337091

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-7, a(2)=-20, a(3)=-27`
-/

namespace A015243.P12759793920870337091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -7, -20, -27] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015243.P12759793920870337091

namespace A015243

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P12759793920870337091.Spec : Prop :=
  ∀ n, P12759793920870337091.a n = A015243 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12759793920870337091.correct : P12759793920870337091.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015243, Nat.add_sub_cancel, A015243.P12759793920870337091.a, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015243, Nat.add_sub_cancel, A015243.P12759793920870337091.a, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015243

/-! ## A015243.P14032840325703319099

`(n-2)*C(2*n, 2)-(2*n+1)*2*n`
-/

namespace A015243.P14032840325703319099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * (Nat.choose (2 * n) 2 : ℤ) - ((2 * n + 1) * (2 * n) : ℤ)

end

end A015243.P14032840325703319099

namespace A015243

/-- `(n-2)*C(2*n, 2)-(2*n+1)*2*n` -/
def P14032840325703319099.Spec : Prop :=
  ∀ n, P14032840325703319099.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P14032840325703319099.correct : P14032840325703319099.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P14032840325703319099.a, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P10913856701998288810

`A015245(n)+2*n²`
-/

namespace A015243.P10913856701998288810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015245 n + (2 * n ^ 2 : ℤ)

end

end A015243.P10913856701998288810

namespace A015243

/-- `A015245(n)+2*n²` -/
def P10913856701998288810.Spec : Prop :=
  ∀ n, P10913856701998288810.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P10913856701998288810.correct : P10913856701998288810.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P10913856701998288810.a, A015243.P656564678258870490.a, A015245, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P5455114378691766795

`A015246(n)+(2*n)²`
-/

namespace A015243.P5455114378691766795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015246 n + ((2 * n) ^ 2 : ℤ)

end

end A015243.P5455114378691766795

namespace A015243

/-- `A015246(n)+(2*n)²` -/
def P5455114378691766795.Spec : Prop :=
  ∀ n, P5455114378691766795.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P5455114378691766795.correct : P5455114378691766795.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P5455114378691766795.a, A015243.P656564678258870490.a, A015246, A015246.P8240661591410173517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P3184418573222070290

`A015240(n)-(2*n)²`
-/

namespace A015243.P3184418573222070290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015240 n - ((2 * n) ^ 2 : ℤ)

end

end A015243.P3184418573222070290

namespace A015243

/-- `A015240(n)-(2*n)²` -/
def P3184418573222070290.Spec : Prop :=
  ∀ n, P3184418573222070290.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P3184418573222070290.correct : P3184418573222070290.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P3184418573222070290.a, A015243.P656564678258870490.a, A015240, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P2520299918494747599

`A015242(n)-2*n²`
-/

namespace A015243.P2520299918494747599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015242 n - (2 * n ^ 2 : ℤ)

end

end A015243.P2520299918494747599

namespace A015243

/-- `A015242(n)-2*n²` -/
def P2520299918494747599.Spec : Prop :=
  ∀ n, P2520299918494747599.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P2520299918494747599.correct : P2520299918494747599.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P2520299918494747599.a, A015243.P656564678258870490.a, A015242, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P2006054862565167338

`A033431(n)-(3*n)²`
-/

namespace A015243.P2006054862565167338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - ((3 * n) ^ 2 : ℤ)

end

end A015243.P2006054862565167338

namespace A015243

/-- `A033431(n)-(3*n)²` -/
def P2006054862565167338.Spec : Prop :=
  ∀ n, P2006054862565167338.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P2006054862565167338.correct : P2006054862565167338.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P2006054862565167338.a, A015243.P656564678258870490.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P582737367163799842

`A015238(n)-6*n²`
-/

namespace A015243.P582737367163799842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015238 n - (6 * n ^ 2 : ℤ)

end

end A015243.P582737367163799842

namespace A015243

/-- `A015238(n)-6*n²` -/
def P582737367163799842.Spec : Prop :=
  ∀ n, P582737367163799842.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P582737367163799842.correct : P582737367163799842.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P582737367163799842.a, A015243.P656564678258870490.a, A015238, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P15909125508130756886

`8*n²-A015234(n)`
-/

namespace A015243.P15909125508130756886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n ^ 2 : ℤ) - A015234 n

end

end A015243.P15909125508130756886

namespace A015243

/-- `8*n²-A015234(n)` -/
def P15909125508130756886.Spec : Prop :=
  ∀ n, P15909125508130756886.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P15909125508130756886.correct : P15909125508130756886.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P15909125508130756886.a, A015243.P656564678258870490.a, A015234, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P14375612970532905792

`A275709(n)-12*n²`
-/

namespace A015243.P14375612970532905792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275709 n - (12 * n ^ 2 : ℤ)

end

end A015243.P14375612970532905792

namespace A015243

/-- `A275709(n)-12*n²` -/
def P14375612970532905792.Spec : Prop :=
  ∀ n, P14375612970532905792.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P14375612970532905792.correct : P14375612970532905792.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P14375612970532905792.a, A015243.P656564678258870490.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P17551264247253612913

`A016742(n)+A015246(n)`
-/

namespace A015243.P17551264247253612913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n + A015246 n

end

end A015243.P17551264247253612913

namespace A015243

/-- `A016742(n)+A015246(n)` -/
def P17551264247253612913.Spec : Prop :=
  ∀ n, P17551264247253612913.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P17551264247253612913.correct : P17551264247253612913.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P17551264247253612913.a, A015243.P656564678258870490.a, A015246, A015246.P8240661591410173517.a, A016742, A016742.P17821809754172938154.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P7043623011009770722

`A033581(n)+A015247(n)`
-/

namespace A015243.P7043623011009770722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + A015247 n

end

end A015243.P7043623011009770722

namespace A015243

/-- `A033581(n)+A015247(n)` -/
def P7043623011009770722.Spec : Prop :=
  ∀ n, P7043623011009770722.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P7043623011009770722.correct : P7043623011009770722.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P7043623011009770722.a, A015243.P656564678258870490.a, A015247, A015247.P18259125441429084346.a, A033581, A033581.P13583599227635646969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P12846887097894357496

`A099721(n)-A033583(n)`
-/

namespace A015243.P12846887097894357496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099721 n - A033583 n

end

end A015243.P12846887097894357496

namespace A015243

/-- `A099721(n)-A033583(n)` -/
def P12846887097894357496.Spec : Prop :=
  ∀ n, P12846887097894357496.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P12846887097894357496.correct : P12846887097894357496.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P12846887097894357496.a, A015243.P656564678258870490.a, A033583, A033583.P12285480609414282410.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P17216896819249629922

`A059722(n)-A092277(n)`
-/

namespace A015243.P17216896819249629922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059722 n - A092277 n

end

end A015243.P17216896819249629922

namespace A015243

/-- `A059722(n)-A092277(n)` -/
def P17216896819249629922.Spec : Prop :=
  ∀ n, P17216896819249629922.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P17216896819249629922.correct : P17216896819249629922.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P17216896819249629922.a, A015243.P656564678258870490.a, A059722, A059722.P11059442351168334169.a, A092277, A092277.P17700678065174571920.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P15763387034584356204

`A015237(n)-A139098(n)`
-/

namespace A015243.P15763387034584356204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - A139098 n

end

end A015243.P15763387034584356204

namespace A015243

/-- `A015237(n)-A139098(n)` -/
def P15763387034584356204.Spec : Prop :=
  ∀ n, P15763387034584356204.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P15763387034584356204.correct : P15763387034584356204.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P15763387034584356204.a, A015243.P656564678258870490.a, A015237, A015237.P2392393478135424708.a, A139098, A139098.P9529922579529552041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P11685445698355134016

`A135713(n)-A022281(n)`
-/

namespace A015243.P11685445698355134016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135713 n - A022281 n

end

end A015243.P11685445698355134016

namespace A015243

/-- `A135713(n)-A022281(n)` -/
def P11685445698355134016.Spec : Prop :=
  ∀ n, P11685445698355134016.a n = A015243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11685445698355134016.correct : P11685445698355134016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015243] [A015243.P11685445698355134016.a, A015243.P656564678258870490.a] [A022281, A022281.P7341575850234213743.a, A135713, A135713.P9407596548467234547.a]

end A015243

/-! ## A015243.P6879370427429254830

`A212133(n)-A033580(n)`
-/

namespace A015243.P6879370427429254830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - A033580 n

end

end A015243.P6879370427429254830

namespace A015243

/-- `A212133(n)-A033580(n)` -/
def P6879370427429254830.Spec : Prop :=
  ∀ n, P6879370427429254830.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P6879370427429254830.correct : P6879370427429254830.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P6879370427429254830.a, A015243.P656564678258870490.a, A033580, A033580.P10508890947649140634.a, A212133, A212133.P14369258408973180320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-! ## A015243.P4657577000051038728

`A033562(n)-A247792(n)`
-/

namespace A015243.P4657577000051038728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033562 n - A247792 n

end

end A015243.P4657577000051038728

namespace A015243

/-- `A033562(n)-A247792(n)` -/
def P4657577000051038728.Spec : Prop :=
  ∀ n, P4657577000051038728.a n = A015243 n

/-- Found by the tactic `unfold_references`. -/
theorem P4657577000051038728.correct : P4657577000051038728.Spec := by
  intro n
  simp only [A015243, Nat.add_sub_cancel, A015243.P4657577000051038728.a, A015243.P656564678258870490.a, A033562, A033562.P8318221385347379331.a, A247792, A247792.P16742175569055729181.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015243

/-!
# A015244: Inverse of 1235th cyclotomic polynomial.

The programs for A015244, there is no canonical definition to state claims against.
-/

/-! ## A015244.P1531561565650267635

`Δ[A080763(∑[A251724(n+1)])]`
-/

namespace A015244.P1531561565650267635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251724 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080763 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A015244.P1531561565650267635

/-!
# A015245: a(n) = (2*n - 11)*n^2.

The programs for A015245, the canonical program `A015245.P18268065709349994577` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015245 has offset 0).

The definition of A015245 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-11)*n²` (program `A015245.P18268065709349994577`, by `A015245.P18268065709349994577.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015245.P18268065709349994577

`(2*n-11)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015245

/-- `(2*n-11)*n²` -/
def P18268065709349994577.Spec : Prop :=
  ∀ n, P18268065709349994577.a n = A015245 n

theorem P18268065709349994577.correct : P18268065709349994577.Spec := by
  intro n
  simp only [A015245]

end A015245

/-! ## A015245.P13923334358469039589

`ogf((-9x+8x^2+13x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015245.P13923334358469039589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -9, 8, 13] [1, -4, 6, -4, 1] n

end

end A015245.P13923334358469039589

namespace A015245

/-- `ogf((-9x+8x^2+13x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P13923334358469039589.Spec : Prop :=
  ∀ n, P13923334358469039589.a n = A015245 n

/-- Found by the tactic `generating_function`. -/
theorem P13923334358469039589.correct : P13923334358469039589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015245, Nat.add_sub_cancel, A015245.P13923334358469039589.a, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015245

/-! ## A015245.P12560852709723273814

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-9, a(2)=-28, a(3)=-45`
-/

namespace A015245.P12560852709723273814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -9, -28, -45] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015245.P12560852709723273814

namespace A015245

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P12560852709723273814.Spec : Prop :=
  ∀ n, P12560852709723273814.a n = A015245 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12560852709723273814.correct : P12560852709723273814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015245, Nat.add_sub_cancel, A015245.P12560852709723273814.a, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015245, Nat.add_sub_cancel, A015245.P12560852709723273814.a, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015245

/-! ## A015245.P12264825559308146170

`A015246(n)+2*n²`
-/

namespace A015245.P12264825559308146170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015246 n + (2 * n ^ 2 : ℤ)

end

end A015245.P12264825559308146170

namespace A015245

/-- `A015246(n)+2*n²` -/
def P12264825559308146170.Spec : Prop :=
  ∀ n, P12264825559308146170.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P12264825559308146170.correct : P12264825559308146170.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P12264825559308146170.a, A015245.P18268065709349994577.a, A015246, A015246.P8240661591410173517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P4091346054448811381

`A015247(n)+(2*n)²`
-/

namespace A015245.P4091346054448811381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015247 n + ((2 * n) ^ 2 : ℤ)

end

end A015245.P4091346054448811381

namespace A015245

/-- `A015247(n)+(2*n)²` -/
def P4091346054448811381.Spec : Prop :=
  ∀ n, P4091346054448811381.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P4091346054448811381.correct : P4091346054448811381.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P4091346054448811381.a, A015245.P18268065709349994577.a, A015247, A015247.P18259125441429084346.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P1505609437185536770

`A015242(n)-(2*n)²`
-/

namespace A015245.P1505609437185536770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015242 n - ((2 * n) ^ 2 : ℤ)

end

end A015245.P1505609437185536770

namespace A015245

/-- `A015242(n)-(2*n)²` -/
def P1505609437185536770.Spec : Prop :=
  ∀ n, P1505609437185536770.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P1505609437185536770.correct : P1505609437185536770.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P1505609437185536770.a, A015245.P18268065709349994577.a, A015242, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P13415240298769574417

`A015243(n)-2*n²`
-/

namespace A015245.P13415240298769574417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015243 n - (2 * n ^ 2 : ℤ)

end

end A015245.P13415240298769574417

namespace A015245

/-- `A015243(n)-2*n²` -/
def P13415240298769574417.Spec : Prop :=
  ∀ n, P13415240298769574417.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P13415240298769574417.correct : P13415240298769574417.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P13415240298769574417.a, A015245.P18268065709349994577.a, A015243, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P5058856051870469074

`6*n²-A015234(n)`
-/

namespace A015245.P5058856051870469074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n ^ 2 : ℤ) - A015234 n

end

end A015245.P5058856051870469074

namespace A015245

/-- `6*n²-A015234(n)` -/
def P5058856051870469074.Spec : Prop :=
  ∀ n, P5058856051870469074.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P5058856051870469074.correct : P5058856051870469074.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P5058856051870469074.a, A015245.P18268065709349994577.a, A015234, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P16830298962580160580

`A015240(n)-6*n²`
-/

namespace A015245.P16830298962580160580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015240 n - (6 * n ^ 2 : ℤ)

end

end A015245.P16830298962580160580

namespace A015245

/-- `A015240(n)-6*n²` -/
def P16830298962580160580.Spec : Prop :=
  ∀ n, P16830298962580160580.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P16830298962580160580.correct : P16830298962580160580.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P16830298962580160580.a, A015245.P18268065709349994577.a, A015240, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P2250357958930433913

`A015238(n)-8*n²`
-/

namespace A015245.P2250357958930433913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015238 n - (8 * n ^ 2 : ℤ)

end

end A015245.P2250357958930433913

namespace A015245

/-- `A015238(n)-8*n²` -/
def P2250357958930433913.Spec : Prop :=
  ∀ n, P2250357958930433913.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P2250357958930433913.correct : P2250357958930433913.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P2250357958930433913.a, A015245.P18268065709349994577.a, A015238, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P14837279279124033080

`A015237(n)-10*n²`
-/

namespace A015245.P14837279279124033080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - (10 * n ^ 2 : ℤ)

end

end A015245.P14837279279124033080

namespace A015245

/-- `A015237(n)-10*n²` -/
def P14837279279124033080.Spec : Prop :=
  ∀ n, P14837279279124033080.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P14837279279124033080.correct : P14837279279124033080.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P14837279279124033080.a, A015245.P18268065709349994577.a, A015237, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P5938868581999967071

`A099721(n)-12*n²`
-/

namespace A015245.P5938868581999967071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099721 n - (12 * n ^ 2 : ℤ)

end

end A015245.P5938868581999967071

namespace A015245

/-- `A099721(n)-12*n²` -/
def P5938868581999967071.Spec : Prop :=
  ∀ n, P5938868581999967071.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P5938868581999967071.correct : P5938868581999967071.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P5938868581999967071.a, A015245.P18268065709349994577.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P3376688986829130499

`A212133(n)-(4*n+1)*2*n`
-/

namespace A015245.P3376688986829130499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - ((4 * n + 1) * (2 * n) : ℤ)

end

end A015245.P3376688986829130499

namespace A015245

/-- `A212133(n)-(4*n+1)*2*n` -/
def P3376688986829130499.Spec : Prop :=
  ∀ n, P3376688986829130499.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P3376688986829130499.correct : P3376688986829130499.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P3376688986829130499.a, A015245.P18268065709349994577.a, A212133, A212133.P14369258408973180320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P14087975623194343841

`A016742(n)+A015247(n)`
-/

namespace A015245.P14087975623194343841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n + A015247 n

end

end A015245.P14087975623194343841

namespace A015245

/-- `A016742(n)+A015247(n)` -/
def P14087975623194343841.Spec : Prop :=
  ∀ n, P14087975623194343841.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P14087975623194343841.correct : P14087975623194343841.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P14087975623194343841.a, A015245.P18268065709349994577.a, A015247, A015247.P18259125441429084346.a, A016742, A016742.P17821809754172938154.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P766909354757608066

`A033431(n)-A033584(n)`
-/

namespace A015245.P766909354757608066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - A033584 n

end

end A015245.P766909354757608066

namespace A015245

/-- `A033431(n)-A033584(n)` -/
def P766909354757608066.Spec : Prop :=
  ∀ n, P766909354757608066.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P766909354757608066.correct : P766909354757608066.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P766909354757608066.a, A015245.P18268065709349994577.a, A033431, A033431.P14261726496554658204.a, A033584, A033584.P5749212620470657919.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P6367142032516263907

`A135713(n)-A022285(n)`
-/

namespace A015245.P6367142032516263907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135713 n - A022285 n

end

end A015245.P6367142032516263907

namespace A015245

/-- `A135713(n)-A022285(n)` -/
def P6367142032516263907.Spec : Prop :=
  ∀ n, P6367142032516263907.a n = A015245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6367142032516263907.correct : P6367142032516263907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015245] [A015245.P6367142032516263907.a, A015245.P18268065709349994577.a] [A022285, A022285.P14339001223144028744.a, A135713, A135713.P9407596548467234547.a]

end A015245

/-! ## A015245.P6386548333217614095

`A163683(n)-A016802(n)`
-/

namespace A015245.P6386548333217614095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163683 n - A016802 n

end

end A015245.P6386548333217614095

namespace A015245

/-- `A163683(n)-A016802(n)` -/
def P6386548333217614095.Spec : Prop :=
  ∀ n, P6386548333217614095.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P6386548333217614095.correct : P6386548333217614095.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P6386548333217614095.a, A015245.P18268065709349994577.a, A016802, A016802.P8146297889048034948.a, A163683, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P16617962158431368166

`A280058(n)-A135705(n)`
-/

namespace A015245.P16617962158431368166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280058 n - A135705 n

end

end A015245.P16617962158431368166

namespace A015245

/-- `A280058(n)-A135705(n)` -/
def P16617962158431368166.Spec : Prop :=
  ∀ n, P16617962158431368166.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P16617962158431368166.correct : P16617962158431368166.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P16617962158431368166.a, A015245.P18268065709349994577.a, A135705, A135705.P9136998948891428335.a, A280058, A280058.P16968223727792884466.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P2488752094538941440

`A275709(n)-A144555(n)`
-/

namespace A015245.P2488752094538941440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275709 n - A144555 n

end

end A015245.P2488752094538941440

namespace A015245

/-- `A275709(n)-A144555(n)` -/
def P2488752094538941440.Spec : Prop :=
  ∀ n, P2488752094538941440.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P2488752094538941440.correct : P2488752094538941440.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P2488752094538941440.a, A015245.P18268065709349994577.a, A144555, A144555.P7867283677367482726.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-! ## A015245.P3656713865890163525

`A187277(n+1)-A081272(n)`
-/

namespace A015245.P3656713865890163525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187277 (n + 1) - A081272 n

end

end A015245.P3656713865890163525

namespace A015245

/-- `A187277(n+1)-A081272(n)` -/
def P3656713865890163525.Spec : Prop :=
  ∀ n, P3656713865890163525.a n = A015245 n

/-- Found by the tactic `unfold_references`. -/
theorem P3656713865890163525.correct : P3656713865890163525.Spec := by
  intro n
  simp only [A015245, Nat.add_sub_cancel, A015245.P3656713865890163525.a, A015245.P18268065709349994577.a, A081272, A081272.P2942107853835122224.a, A187277, A187277.P941434387435749757.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015245

/-!
# A015246: a(n) = (2*n - 13)*n^2.

The programs for A015246, the canonical program `A015246.P8240661591410173517` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015246 has offset 0).

The definition of A015246 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-13)*n²` (program `A015246.P8240661591410173517`, by `A015246.P8240661591410173517.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015246.P8240661591410173517

`(2*n-13)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015246

/-- `(2*n-13)*n²` -/
def P8240661591410173517.Spec : Prop :=
  ∀ n, P8240661591410173517.a n = A015246 n

theorem P8240661591410173517.correct : P8240661591410173517.Spec := by
  intro n
  simp only [A015246]

end A015246

/-! ## A015246.P7602112186462051355

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-11, a(2)=-36, a(3)=-63`
-/

namespace A015246.P7602112186462051355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -11, -36, -63] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015246.P7602112186462051355

namespace A015246

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P7602112186462051355.Spec : Prop :=
  ∀ n, P7602112186462051355.a n = A015246 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7602112186462051355.correct : P7602112186462051355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015246, Nat.add_sub_cancel, A015246.P7602112186462051355.a, A015246.P8240661591410173517.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015246, Nat.add_sub_cancel, A015246.P7602112186462051355.a, A015246.P8240661591410173517.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015246

/-! ## A015246.P15447124819410656591

`A015247(n)+2*n²`
-/

namespace A015246.P15447124819410656591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015247 n + (2 * n ^ 2 : ℤ)

end

end A015246.P15447124819410656591

namespace A015246

/-- `A015247(n)+2*n²` -/
def P15447124819410656591.Spec : Prop :=
  ∀ n, P15447124819410656591.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P15447124819410656591.correct : P15447124819410656591.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P15447124819410656591.a, A015246.P8240661591410173517.a, A015247, A015247.P18259125441429084346.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P5391848736879037797

`(2*n)²-A015234(n)`
-/

namespace A015246.P5391848736879037797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) - A015234 n

end

end A015246.P5391848736879037797

namespace A015246

/-- `(2*n)²-A015234(n)` -/
def P5391848736879037797.Spec : Prop :=
  ∀ n, P5391848736879037797.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P5391848736879037797.correct : P5391848736879037797.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P5391848736879037797.a, A015246.P8240661591410173517.a, A015234, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P13535362551433763206

`A015243(n)-(2*n)²`
-/

namespace A015246.P13535362551433763206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015243 n - ((2 * n) ^ 2 : ℤ)

end

end A015246.P13535362551433763206

namespace A015246

/-- `A015243(n)-(2*n)²` -/
def P13535362551433763206.Spec : Prop :=
  ∀ n, P13535362551433763206.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P13535362551433763206.correct : P13535362551433763206.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P13535362551433763206.a, A015246.P8240661591410173517.a, A015243, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P15694659477875514125

`A015245(n)-2*n²`
-/

namespace A015246.P15694659477875514125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015245 n - (2 * n ^ 2 : ℤ)

end

end A015246.P15694659477875514125

namespace A015246

/-- `A015245(n)-2*n²` -/
def P15694659477875514125.Spec : Prop :=
  ∀ n, P15694659477875514125.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P15694659477875514125.correct : P15694659477875514125.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P15694659477875514125.a, A015246.P8240661591410173517.a, A015245, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P1461752917196814880

`A015242(n)-6*n²`
-/

namespace A015246.P1461752917196814880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015242 n - (6 * n ^ 2 : ℤ)

end

end A015246.P1461752917196814880

namespace A015246

/-- `A015242(n)-6*n²` -/
def P1461752917196814880.Spec : Prop :=
  ∀ n, P1461752917196814880.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P1461752917196814880.correct : P1461752917196814880.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P1461752917196814880.a, A015246.P8240661591410173517.a, A015242, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P3396751646144747483

`A015240(n)-8*n²`
-/

namespace A015246.P3396751646144747483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015240 n - (8 * n ^ 2 : ℤ)

end

end A015246.P3396751646144747483

namespace A015246

/-- `A015240(n)-8*n²` -/
def P3396751646144747483.Spec : Prop :=
  ∀ n, P3396751646144747483.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P3396751646144747483.correct : P3396751646144747483.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P3396751646144747483.a, A015246.P8240661591410173517.a, A015240, A015240.P5000654862916003814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P526198643180020209

`A015238(n)-10*n²`
-/

namespace A015246.P526198643180020209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015238 n - (10 * n ^ 2 : ℤ)

end

end A015246.P526198643180020209

namespace A015246

/-- `A015238(n)-10*n²` -/
def P526198643180020209.Spec : Prop :=
  ∀ n, P526198643180020209.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P526198643180020209.correct : P526198643180020209.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P526198643180020209.a, A015246.P8240661591410173517.a, A015238, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P13037402650135315337

`A015237(n)-12*n²`
-/

namespace A015246.P13037402650135315337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - (12 * n ^ 2 : ℤ)

end

end A015246.P13037402650135315337

namespace A015246

/-- `A015237(n)-12*n²` -/
def P13037402650135315337.Spec : Prop :=
  ∀ n, P13037402650135315337.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P13037402650135315337.correct : P13037402650135315337.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P13037402650135315337.a, A015246.P8240661591410173517.a, A015237, A015237.P2392393478135424708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P13959605733749848825

`A135713(n)-A022289(n)`
-/

namespace A015246.P13959605733749848825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135713 n - A022289 n

end

end A015246.P13959605733749848825

namespace A015246

/-- `A135713(n)-A022289(n)` -/
def P13959605733749848825.Spec : Prop :=
  ∀ n, P13959605733749848825.a n = A015246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13959605733749848825.correct : P13959605733749848825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015246] [A015246.P13959605733749848825.a, A015246.P8240661591410173517.a] [A022289, A022289.P6025374686438642448.a, A135713, A135713.P9407596548467234547.a]

end A015246

/-! ## A015246.P766308026198637738

`A033431(n)-A152742(n)`
-/

namespace A015246.P766308026198637738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - A152742 n

end

end A015246.P766308026198637738

namespace A015246

/-- `A033431(n)-A152742(n)` -/
def P766308026198637738.Spec : Prop :=
  ∀ n, P766308026198637738.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P766308026198637738.correct : P766308026198637738.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P766308026198637738.a, A015246.P8240661591410173517.a, A033431, A033431.P14261726496554658204.a, A152742, A152742.P4687310680346739208.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P16389910899808692651

`A099721(n)-A144555(n)`
-/

namespace A015246.P16389910899808692651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099721 n - A144555 n

end

end A015246.P16389910899808692651

namespace A015246

/-- `A099721(n)-A144555(n)` -/
def P16389910899808692651.Spec : Prop :=
  ∀ n, P16389910899808692651.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P16389910899808692651.correct : P16389910899808692651.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P16389910899808692651.a, A015246.P8240661591410173517.a, A099721, A099721.P13421266014638133477.a, A144555, A144555.P7867283677367482726.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P17746084861605275459

`A275709(n)-A016802(n)`
-/

namespace A015246.P17746084861605275459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275709 n - A016802 n

end

end A015246.P17746084861605275459

namespace A015246

/-- `A275709(n)-A016802(n)` -/
def P17746084861605275459.Spec : Prop :=
  ∀ n, P17746084861605275459.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P17746084861605275459.correct : P17746084861605275459.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P17746084861605275459.a, A015246.P8240661591410173517.a, A016802, A016802.P8146297889048034948.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P1342263079855814560

`A163815(n)-A144314(n)`
-/

namespace A015246.P1342263079855814560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163815 n - A144314 n

end

end A015246.P1342263079855814560

namespace A015246

/-- `A163815(n)-A144314(n)` -/
def P1342263079855814560.Spec : Prop :=
  ∀ n, P1342263079855814560.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P1342263079855814560.correct : P1342263079855814560.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P1342263079855814560.a, A015246.P8240661591410173517.a, A144314, A144314.P8498779635623249334.a, A163815, A163815.P6753554903624383614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P9545052799005937433

`A163683(n)-A195321(n)`
-/

namespace A015246.P9545052799005937433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163683 n - A195321 n

end

end A015246.P9545052799005937433

namespace A015246

/-- `A163683(n)-A195321(n)` -/
def P9545052799005937433.Spec : Prop :=
  ∀ n, P9545052799005937433.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P9545052799005937433.correct : P9545052799005937433.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P9545052799005937433.a, A015246.P8240661591410173517.a, A163683, A163683.P9077121025577207897.a, A195321, A195321.P9690014683711486293.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P5886506525278736385

`A172073(n)-A268351(n)`
-/

namespace A015246.P5886506525278736385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172073 n - A268351 n

end

end A015246.P5886506525278736385

namespace A015246

/-- `A172073(n)-A268351(n)` -/
def P5886506525278736385.Spec : Prop :=
  ∀ n, P5886506525278736385.a n = A015246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5886506525278736385.correct : P5886506525278736385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015246] [A015246.P5886506525278736385.a, A015246.P8240661591410173517.a] [A172073, A172073.P11123203697136420528.a, A268351, A268351.P3116761459007713392.a]

end A015246

/-! ## A015246.P7462685470753135426

`A047672(n+1)-A082041(n)`
-/

namespace A015246.P7462685470753135426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047672 (n + 1) - A082041 n

end

end A015246.P7462685470753135426

namespace A015246

/-- `A047672(n+1)-A082041(n)` -/
def P7462685470753135426.Spec : Prop :=
  ∀ n, P7462685470753135426.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P7462685470753135426.correct : P7462685470753135426.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P7462685470753135426.a, A015246.P8240661591410173517.a, A047672, A047672.P12291547493279462184.a, A082041, A082041.P4769740866210431926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-! ## A015246.P9096579844204675949

`A005898(n)-A143854(n+1)`
-/

namespace A015246.P9096579844204675949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n - A143854 (n + 1)

end

end A015246.P9096579844204675949

namespace A015246

/-- `A005898(n)-A143854(n+1)` -/
def P9096579844204675949.Spec : Prop :=
  ∀ n, P9096579844204675949.a n = A015246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9096579844204675949.correct : P9096579844204675949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015246] [A015246.P9096579844204675949.a, A015246.P8240661591410173517.a] [A005898, A005898.P8127451400230703254.a, A143854, A143854.P12491380664692386152.a]

end A015246

/-! ## A015246.P6166691568298940528

`A181617(n+1)-A064761(n)`
-/

namespace A015246.P6166691568298940528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181617 (n + 1) - A064761 n

end

end A015246.P6166691568298940528

namespace A015246

/-- `A181617(n+1)-A064761(n)` -/
def P6166691568298940528.Spec : Prop :=
  ∀ n, P6166691568298940528.a n = A015246 n

/-- Found by the tactic `unfold_references`. -/
theorem P6166691568298940528.correct : P6166691568298940528.Spec := by
  intro n
  simp only [A015246, Nat.add_sub_cancel, A015246.P6166691568298940528.a, A015246.P8240661591410173517.a, A064761, A064761.P5984238371699821623.a, A181617, A181617.P16189160245016811923.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015246

/-!
# A015247: a(n) = (2*n - 15)*n^2.

The programs for A015247, the canonical program `A015247.P18259125441429084346` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015247 has offset 0).

The definition of A015247 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-15)*n²` (program `A015247.P18259125441429084346`, by `A015247.P18259125441429084346.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A015247.P18259125441429084346

`(2*n-15)*n²`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015247

/-- `(2*n-15)*n²` -/
def P18259125441429084346.Spec : Prop :=
  ∀ n, P18259125441429084346.a n = A015247 n

theorem P18259125441429084346.correct : P18259125441429084346.Spec := by
  intro n
  simp only [A015247]

end A015247

/-! ## A015247.P11638133448301603019

`ogf((-13x+8x^2+17x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A015247.P11638133448301603019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -13, 8, 17] [1, -4, 6, -4, 1] n

end

end A015247.P11638133448301603019

namespace A015247

/-- `ogf((-13x+8x^2+17x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P11638133448301603019.Spec : Prop :=
  ∀ n, P11638133448301603019.a n = A015247 n

/-- Found by the tactic `generating_function`. -/
theorem P11638133448301603019.correct : P11638133448301603019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015247, Nat.add_sub_cancel, A015247.P11638133448301603019.a, A015247.P18259125441429084346.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015247

/-! ## A015247.P7445682813523708740

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-13, a(2)=-44, a(3)=-81`
-/

namespace A015247.P7445682813523708740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -13, -44, -81] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A015247.P7445682813523708740

namespace A015247

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P7445682813523708740.Spec : Prop :=
  ∀ n, P7445682813523708740.a n = A015247 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7445682813523708740.correct : P7445682813523708740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A015247, Nat.add_sub_cancel, A015247.P7445682813523708740.a, A015247.P18259125441429084346.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A015247, Nat.add_sub_cancel, A015247.P7445682813523708740.a, A015247.P18259125441429084346.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015247

/-! ## A015247.P11789104248369608361

`2*n²-A015234(n)`
-/

namespace A015247.P11789104248369608361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - A015234 n

end

end A015247.P11789104248369608361

namespace A015247

/-- `2*n²-A015234(n)` -/
def P11789104248369608361.Spec : Prop :=
  ∀ n, P11789104248369608361.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P11789104248369608361.correct : P11789104248369608361.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P11789104248369608361.a, A015247.P18259125441429084346.a, A015234, A015234.P16903287124291365172.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P3188876192378392562

`A015245(n)-(2*n)²`
-/

namespace A015247.P3188876192378392562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015245 n - ((2 * n) ^ 2 : ℤ)

end

end A015247.P3188876192378392562

namespace A015247

/-- `A015245(n)-(2*n)²` -/
def P3188876192378392562.Spec : Prop :=
  ∀ n, P3188876192378392562.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P3188876192378392562.correct : P3188876192378392562.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P3188876192378392562.a, A015247.P18259125441429084346.a, A015245, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P2374452965454483076

`A015246(n)-2*n²`
-/

namespace A015247.P2374452965454483076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015246 n - (2 * n ^ 2 : ℤ)

end

end A015247.P2374452965454483076

namespace A015247

/-- `A015246(n)-2*n²` -/
def P2374452965454483076.Spec : Prop :=
  ∀ n, P2374452965454483076.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P2374452965454483076.correct : P2374452965454483076.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P2374452965454483076.a, A015247.P18259125441429084346.a, A015246, A015246.P8240661591410173517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P16586372047909743460

`A099721(n)-(4*n)²`
-/

namespace A015247.P16586372047909743460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099721 n - ((4 * n) ^ 2 : ℤ)

end

end A015247.P16586372047909743460

namespace A015247

/-- `A099721(n)-(4*n)²` -/
def P16586372047909743460.Spec : Prop :=
  ∀ n, P16586372047909743460.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P16586372047909743460.correct : P16586372047909743460.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P16586372047909743460.a, A015247.P18259125441429084346.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P8865646197614984343

`A015243(n)-6*n²`
-/

namespace A015247.P8865646197614984343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015243 n - (6 * n ^ 2 : ℤ)

end

end A015247.P8865646197614984343

namespace A015247

/-- `A015243(n)-6*n²` -/
def P8865646197614984343.Spec : Prop :=
  ∀ n, P8865646197614984343.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P8865646197614984343.correct : P8865646197614984343.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P8865646197614984343.a, A015247.P18259125441429084346.a, A015243, A015243.P656564678258870490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P8918224599864833307

`A015242(n)-8*n²`
-/

namespace A015247.P8918224599864833307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015242 n - (8 * n ^ 2 : ℤ)

end

end A015247.P8918224599864833307

namespace A015247

/-- `A015242(n)-8*n²` -/
def P8918224599864833307.Spec : Prop :=
  ∀ n, P8918224599864833307.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P8918224599864833307.correct : P8918224599864833307.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P8918224599864833307.a, A015247.P18259125441429084346.a, A015242, A015242.P7436242333656927061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P10350656802028400580

`A015238(n)-12*n²`
-/

namespace A015247.P10350656802028400580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015238 n - (12 * n ^ 2 : ℤ)

end

end A015247.P10350656802028400580

namespace A015247

/-- `A015238(n)-12*n²` -/
def P10350656802028400580.Spec : Prop :=
  ∀ n, P10350656802028400580.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P10350656802028400580.correct : P10350656802028400580.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P10350656802028400580.a, A015247.P18259125441429084346.a, A015238, A015238.P18123639342462093912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P3731865144099745739

`A015240(n)-A033583(n)`
-/

namespace A015247.P3731865144099745739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015240 n - A033583 n

end

end A015247.P3731865144099745739

namespace A015247

/-- `A015240(n)-A033583(n)` -/
def P3731865144099745739.Spec : Prop :=
  ∀ n, P3731865144099745739.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P3731865144099745739.correct : P3731865144099745739.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P3731865144099745739.a, A015247.P18259125441429084346.a, A015240, A015240.P5000654862916003814.a, A033583, A033583.P12285480609414282410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P9753625351098591616

`A033431(n)-A064761(n)`
-/

namespace A015247.P9753625351098591616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - A064761 n

end

end A015247.P9753625351098591616

namespace A015247

/-- `A033431(n)-A064761(n)` -/
def P9753625351098591616.Spec : Prop :=
  ∀ n, P9753625351098591616.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P9753625351098591616.correct : P9753625351098591616.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P9753625351098591616.a, A015247.P18259125441429084346.a, A033431, A033431.P14261726496554658204.a, A064761, A064761.P5984238371699821623.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P3672007176852612307

`A015237(n)-A144555(n)`
-/

namespace A015247.P3672007176852612307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - A144555 n

end

end A015247.P3672007176852612307

namespace A015247

/-- `A015237(n)-A144555(n)` -/
def P3672007176852612307.Spec : Prop :=
  ∀ n, P3672007176852612307.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P3672007176852612307.correct : P3672007176852612307.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P3672007176852612307.a, A015247.P18259125441429084346.a, A015237, A015237.P2392393478135424708.a, A144555, A144555.P7867283677367482726.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P11323815308614666490

`A163683(n)-A195322(n)`
-/

namespace A015247.P11323815308614666490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163683 n - A195322 n

end

end A015247.P11323815308614666490

namespace A015247

/-- `A163683(n)-A195322(n)` -/
def P11323815308614666490.Spec : Prop :=
  ∀ n, P11323815308614666490.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P11323815308614666490.correct : P11323815308614666490.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P11323815308614666490.a, A015247.P18259125441429084346.a, A163683, A163683.P9077121025577207897.a, A195322, A195322.P14642345599838426870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P4177396206946141969

`A275709(n)-A195321(n)`
-/

namespace A015247.P4177396206946141969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275709 n - A195321 n

end

end A015247.P4177396206946141969

namespace A015247

/-- `A275709(n)-A195321(n)` -/
def P4177396206946141969.Spec : Prop :=
  ∀ n, P4177396206946141969.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P4177396206946141969.correct : P4177396206946141969.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P4177396206946141969.a, A015247.P18259125441429084346.a, A195321, A195321.P9690014683711486293.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P691856899724730399

`A181617(n+1)-A244630(n)`
-/

namespace A015247.P691856899724730399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181617 (n + 1) - A244630 n

end

end A015247.P691856899724730399

namespace A015247

/-- `A181617(n+1)-A244630(n)` -/
def P691856899724730399.Spec : Prop :=
  ∀ n, P691856899724730399.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P691856899724730399.correct : P691856899724730399.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P691856899724730399.a, A015247.P18259125441429084346.a, A181617, A181617.P16189160245016811923.a, A244630, A244630.P17246717711598176874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P17222420061178175184

`A163683(n)-2*A033583(n)`
-/

namespace A015247.P17222420061178175184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163683 n - 2 * A033583 n

end

end A015247.P17222420061178175184

namespace A015247

/-- `A163683(n)-2*A033583(n)` -/
def P17222420061178175184.Spec : Prop :=
  ∀ n, P17222420061178175184.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P17222420061178175184.correct : P17222420061178175184.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P17222420061178175184.a, A015247.P18259125441429084346.a, A033583, A033583.P12285480609414282410.a, A163683, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P15173658117885367255

`n*A139578(n)-A064763(n)`
-/

namespace A015247.P15173658117885367255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A139578 n - A064763 n

end

end A015247.P15173658117885367255

namespace A015247

/-- `n*A139578(n)-A064763(n)` -/
def P15173658117885367255.Spec : Prop :=
  ∀ n, P15173658117885367255.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P15173658117885367255.correct : P15173658117885367255.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P15173658117885367255.a, A015247.P18259125441429084346.a, A064763, A064763.P5638320516339495305.a, A139578, A139578.P1798970913824919969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P14713118000465038957

`A015245(n)-A001105(n)-A001105(n)`
-/

namespace A015247.P14713118000465038957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015245 n - A001105 n - A001105 n

end

end A015247.P14713118000465038957

namespace A015247

/-- `A015245(n)-A001105(n)-A001105(n)` -/
def P14713118000465038957.Spec : Prop :=
  ∀ n, P14713118000465038957.a n = A015247 n

/-- Found by the tactic `unfold_references`. -/
theorem P14713118000465038957.correct : P14713118000465038957.Spec := by
  intro n
  simp only [A015247, Nat.add_sub_cancel, A015247.P14713118000465038957.a, A015247.P18259125441429084346.a, A001105, A001105.P6098599260439307493.a, A015245, A015245.P18268065709349994577.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A015247

/-! ## A015247.P8858226756883504701

`n*A000217(2*n+1)-A022267(2*n)`
-/

namespace A015247.P8858226756883504701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000217 (2 * n + 1) - A022267 (2 * n)

end

end A015247.P8858226756883504701

namespace A015247

/-- `n*A000217(2*n+1)-A022267(2*n)` -/
def P8858226756883504701.Spec : Prop :=
  ∀ n, P8858226756883504701.a n = A015247 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8858226756883504701.correct : P8858226756883504701.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015247] [A015247.P8858226756883504701.a, A015247.P18259125441429084346.a] [A000217, A000217.P10269402890581615239.a, A022267, A022267.P13664173545083149253.a]

end A015247

/-!
# A015248: Inverse of 1239th cyclotomic polynomial.

The programs for A015248, there is no canonical definition to state claims against.
-/

/-! ## A015248.P13108608443572686735

`A015290(lt[10, A363146(4*n+5)])`
-/

namespace A015248.P13108608443572686735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363146 (4 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015290 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A015248.P13108608443572686735

/-! ## A015248.P15267812379488730902

`A014562(A339170(1+n))*A014618(n)`
-/

namespace A015248.P15267812379488730902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014562 (A339170 (1 + n)).toNat * A014618 n

end

end A015248.P15267812379488730902

/-!
# A015249: Gaussian binomial coefficient [ n,2 ] for q = -2.

The programs for A015249, the canonical program `A015249.P17924201556753377497` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015249 has offset 2).

The definition of A015249 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015249.P13356050326406157524

`ogf(1/(1-3x-6x^2+8x^3))`
-/

namespace A015249.P13356050326406157524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, -6, 8] n

end

end A015249.P13356050326406157524

namespace A015249

/-- `ogf(1/(1-3x-6x^2+8x^3))` -/
def P13356050326406157524.Spec : Prop :=
  ∀ n, P13356050326406157524.a n = A015249 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P13356050326406157524.correct : P13356050326406157524.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015249, Nat.add_sub_cancel, A015249.P13356050326406157524.a, A015249.P17924201556753377497.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A015249

/-! ## A015249.P17924201556753377497

`3*a(n-1)+6*a(n-2)-8*a(n-3)` with `a(0)=1, a(1)=3, a(2)=15`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015249

/-- `3*a(n-1)+6*a(n-2)-8*a(n-3)` -/
def P17924201556753377497.Spec : Prop :=
  ∀ n, P17924201556753377497.a n = A015249 (n + 2)

theorem P17924201556753377497.correct : P17924201556753377497.Spec := by
  intro n
  simp only [A015249, Nat.add_sub_cancel]

end A015249

/-! ## A015249.P11088744132348091463

`(4^(n+2)-2+(-1)^(n+2)*2^(n+2))/18`
-/

namespace A015249.P11088744132348091463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ (n + 2) : ℤ) - 2 + (-1) ^ (n + 2) * (2 ^ (n + 2) : ℤ) : ℚ) / 18

end

end A015249.P11088744132348091463

namespace A015249

/-- `(4^(n+2)-2+(-1)^(n+2)*2^(n+2))/18` -/
def P11088744132348091463.Spec : Prop :=
  ∀ n, P11088744132348091463.a n = (A015249 (n + 2) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11088744132348091463.correct : P11088744132348091463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A015249, Nat.add_sub_cancel, A015249.P11088744132348091463.a, A015249.P17924201556753377497.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A015249, Nat.add_sub_cancel, A015249.P11088744132348091463.a, A015249.P17924201556753377497.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015249

/-! ## A015249.P8714664969605845735

`∑[lcm(2^n, ∑[(-2)^n])]`
-/

namespace A015249.P8714664969605845735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ n : ℤ) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015249.P8714664969605845735

namespace A015249

/-- `∑[lcm(2^n, ∑[(-2)^n])]` -/
def P8714664969605845735.Spec : Prop :=
  ∀ n, (P8714664969605845735.a n : ℤ) = A015249 (n + 2)

end A015249

/-! ## A015249.P8818439789625310467

`∑[4^n-2*a(n-1)]` with `a(0)=1`
-/

namespace A015249.P8818439789625310467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 ^ n : ℤ) - 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015249.P8818439789625310467

namespace A015249

/-- `∑[4^n-2*a(n-1)]` -/
def P8818439789625310467.Spec : Prop :=
  ∀ n, P8818439789625310467.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P8818439789625310467.correct : P8818439789625310467.Spec := by
  sequence_tactic Tactics.keepers_merged [A015249] [A015249.P8818439789625310467.f1, A015249.P8818439789625310467.a, A015249.P17924201556753377497.a] []

end A015249

/-! ## A015249.P6028346700168847332

`∑[4^n-a(n-1)-a(n-1)]` with `a(0)=1`
-/

namespace A015249.P6028346700168847332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 ^ n : ℤ) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015249.P6028346700168847332

namespace A015249

/-- `∑[4^n-a(n-1)-a(n-1)]` -/
def P6028346700168847332.Spec : Prop :=
  ∀ n, P6028346700168847332.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P6028346700168847332.correct : P6028346700168847332.Spec := by
  sequence_tactic Tactics.keepers_merged [A015249] [A015249.P6028346700168847332.f1, A015249.P6028346700168847332.a, A015249.P17924201556753377497.a] []

end A015249

/-! ## A015249.P13534447745021022819

`2*(a(n-1)+4*a(n-2))+1` with `a(0)=1, a(1)=3`
-/

namespace A015249.P13534447745021022819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (a (n - 1) + 4 * a (n - 2)) + 1

end

end A015249.P13534447745021022819

namespace A015249

/-- `2*(a(n-1)+4*a(n-2))+1` -/
def P13534447745021022819.Spec : Prop :=
  ∀ n, (P13534447745021022819.a n : ℤ) = A015249 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P13534447745021022819.correct : P13534447745021022819.Spec := by
  sequence_tactic Tactics.keepers_merged [A015249] [A015249.P13534447745021022819.a, A015249.P17924201556753377497.a] []

end A015249

/-! ## A015249.P6931344164137819788

`xor(1, 2*(4-(4*(1-a(n-2))-a(n-1))))` with `a(0)=1, a(1)=3`
-/

namespace A015249.P6931344164137819788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor 1 (2 * (4 - (4 * (1 - a (n - 2)) - a (n - 1))))

end

end A015249.P6931344164137819788

namespace A015249

/-- `xor(1, 2*(4-(4*(1-a(n-2))-a(n-1))))` -/
def P6931344164137819788.Spec : Prop :=
  ∀ n, P6931344164137819788.a n = A015249 (n + 2)

end A015249

/-! ## A015249.P17685025503772599553

`A084175(n+1)`
-/

namespace A015249.P17685025503772599553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 (n + 1)

end

end A015249.P17685025503772599553

namespace A015249

/-- `A084175(n+1)` -/
def P17685025503772599553.Spec : Prop :=
  ∀ n, P17685025503772599553.a n = A015249 (n + 2)

end A015249

/-! ## A015249.P6622573035676498489

`A084152(n+2)`
-/

namespace A015249.P6622573035676498489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084152 (n + 2)

end

end A015249.P6622573035676498489

namespace A015249

/-- `A084152(n+2)` -/
def P6622573035676498489.Spec : Prop :=
  ∀ n, P6622573035676498489.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6622573035676498489.correct : P6622573035676498489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P6622573035676498489.a, A015249.P17924201556753377497.a] [A084152, A084152.P7589599783554655838.a]

end A015249

/-! ## A015249.P1235745144988502497

`∑[∑[A003665(n)]]`
-/

namespace A015249.P1235745144988502497
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003665 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015249.P1235745144988502497

namespace A015249

/-- `∑[∑[A003665(n)]]` -/
def P1235745144988502497.Spec : Prop :=
  ∀ n, P1235745144988502497.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1235745144988502497.correct : P1235745144988502497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P1235745144988502497.f2, A015249.P1235745144988502497.f1, A015249.P1235745144988502497.a, A015249.P17924201556753377497.a] [A003665, A003665.P2110433556491732309.a]

end A015249

/-! ## A015249.P2834116349294159127

`∑[A003683(n+1)]`
-/

namespace A015249.P2834116349294159127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015249.P2834116349294159127

namespace A015249

/-- `∑[A003683(n+1)]` -/
def P2834116349294159127.Spec : Prop :=
  ∀ n, P2834116349294159127.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2834116349294159127.correct : P2834116349294159127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P2834116349294159127.f1, A015249.P2834116349294159127.a, A015249.P17924201556753377497.a] [A003683, A003683.P2129763581421799269.a]

end A015249

/-! ## A015249.P16083038439099111857

`A138477(2*(n+1))`
-/

namespace A015249.P16083038439099111857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138477 (2 * (n + 1))

end

end A015249.P16083038439099111857

namespace A015249

/-- `A138477(2*(n+1))` -/
def P16083038439099111857.Spec : Prop :=
  ∀ n, P16083038439099111857.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16083038439099111857.correct : P16083038439099111857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P16083038439099111857.a, A015249.P17924201556753377497.a] [A138477, A138477.P6950816637406160227.a]

end A015249

/-! ## A015249.P8079129481220306728

`A138495(2*(n+1))`
-/

namespace A015249.P8079129481220306728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138495 (2 * (n + 1))

end

end A015249.P8079129481220306728

namespace A015249

/-- `A138495(2*(n+1))` -/
def P8079129481220306728.Spec : Prop :=
  ∀ n, P8079129481220306728.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8079129481220306728.correct : P8079129481220306728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P8079129481220306728.a, A015249.P17924201556753377497.a] [A138495, A138495.P3554219175569116323.a]

end A015249

/-! ## A015249.P5392890108514521230

`record[A084175(abs(1-n))]`
-/

namespace A015249.P5392890108514521230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015249.P5392890108514521230

namespace A015249

/-- `record[A084175(abs(1-n))]` -/
def P5392890108514521230.Spec : Prop :=
  ∀ n, P5392890108514521230.a n = A015249 (n + 2)

end A015249

/-! ## A015249.P4806598893663475090

`record[A084152(abs(2-n))]`
-/

namespace A015249.P4806598893663475090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084152 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015249.P4806598893663475090

namespace A015249

/-- `record[A084152(abs(2-n))]` -/
def P4806598893663475090.Spec : Prop :=
  ∀ n, P4806598893663475090.a n = A015249 (n + 2)

end A015249

/-! ## A015249.P14106149539505998395

`A110953(n)+a(n-1)` with `a(0)=1`
-/

namespace A015249.P14106149539505998395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110953 n + a (n - 1)

end

end A015249.P14106149539505998395

namespace A015249

/-- `A110953(n)+a(n-1)` -/
def P14106149539505998395.Spec : Prop :=
  ∀ n, P14106149539505998395.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14106149539505998395.correct : P14106149539505998395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P14106149539505998395.a, A015249.P17924201556753377497.a] [A110953, A110953.P7812547546989050084.a]

end A015249

/-! ## A015249.P9766115160742097567

`A108924(n)+A002450(n)`
-/

namespace A015249.P9766115160742097567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108924 n + A002450 n

end

end A015249.P9766115160742097567

namespace A015249

/-- `A108924(n)+A002450(n)` -/
def P9766115160742097567.Spec : Prop :=
  ∀ n, P9766115160742097567.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9766115160742097567.correct : P9766115160742097567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P9766115160742097567.a, A015249.P17924201556753377497.a] [A002450, A002450.P11965591501849022414.a, A108924, A108924.P6814578711400109790.a]

end A015249

/-! ## A015249.P2946353615980538350

`A000302(n)-A139818(n)`
-/

namespace A015249.P2946353615980538350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n - A139818 n

end

end A015249.P2946353615980538350

namespace A015249

/-- `A000302(n)-A139818(n)` -/
def P2946353615980538350.Spec : Prop :=
  ∀ n, P2946353615980538350.a n = A015249 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2946353615980538350.correct : P2946353615980538350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015249] [A015249.P2946353615980538350.a, A015249.P17924201556753377497.a] [A000302, A000302.P5166485833484575275.a, A139818, A139818.P5024035291763864195.a]

end A015249

/-! ## A015249.P15254735283804348386

`lcm(A077925(n), A283642(n))`
-/

namespace A015249.P15254735283804348386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A077925 n) (A283642 n)

end

end A015249.P15254735283804348386

namespace A015249

/-- `lcm(A077925(n), A283642(n))` -/
def P15254735283804348386.Spec : Prop :=
  ∀ n, (P15254735283804348386.a n : ℤ) = A015249 (n + 2)

end A015249

/-!
# A015250: Inverse of 1241st cyclotomic polynomial.

The programs for A015250, there is no canonical definition to state claims against.
-/

/-! ## A015250.P10444973165709339244

`A016240(A239161(n+2)-A020985(2*n+1))`
-/

namespace A015250.P10444973165709339244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016240 (A239161 (n + 2) - A020985 (2 * n + 1)).toNat

end

end A015250.P10444973165709339244

/-! ## A015250.P2738220146575454189

`A015918(lt[1, A235791(9*(2*n+1)+1)])`
-/

namespace A015250.P2738220146575454189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235791 (9 * (2 * n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015918 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A015250.P2738220146575454189

/-! ## A015250.P4791971552213975877

`∑[A197870(11*xor(n, A000040(2*n+3)))]`
-/

namespace A015250.P4791971552213975877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197870 (11 * Int.xor (n : ℤ) (A000040 (2 * n + 3))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015250.P4791971552213975877

/-! ## A015250.P5497178015577706083

`1-∑[char[A129227(A001861(n+3)/2)]]%3`
-/

namespace A015250.P5497178015577706083
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129227 (SequenceMachineLib.roundAway ((A001861 (n + 3) : ℚ) / 2)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ)

end

end A015250.P5497178015577706083

/-! ## A015250.P10672403354737905385

`1-∑[char[A129227(A205714((n+1)²+n))]]%3`
-/

namespace A015250.P10672403354737905385
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129227 (A205714 ((n + 1) ^ 2 + n)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ)

end

end A015250.P10672403354737905385

/-! ## A015250.P8102669423315410019

`C(3, A181834(n))%2`
-/

namespace A015250.P8102669423315410019
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A181834 n).toNat % 2

end

end A015250.P8102669423315410019

/-! ## A015250.P527019996940713195

`round((n+1)/A267301(n+1))`
-/

namespace A015250.P527019996940713195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A267301 (n + 1) : ℚ))

end

end A015250.P527019996940713195

/-! ## A015250.P2171083668303134757

`C(n, comp[A196089(2*(n+1))])`
-/

namespace A015250.P2171083668303134757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196089 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A015250.P2171083668303134757

/-! ## A015250.P4431018531975570285

`round(root(round(6/A156349(n+1)), 6))`
-/

namespace A015250.P4431018531975570285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway (6 / (A156349 (n + 1) : ℚ)) : ℝ) ^ (1 / (6 : ℝ)))

end

end A015250.P4431018531975570285

/-! ## A015250.P8651209497885602844

`A000035(C(3, A181834(n)))`
-/

namespace A015250.P8651209497885602844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Nat.choose 3 (A181834 n).toNat)

end

end A015250.P8651209497885602844

/-!
# A015251: Gaussian binomial coefficient [ n,2 ] for q = -3.

The programs for A015251, the canonical program `A015251.P9131588482668412686` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015251 has offset 2).

The definition of A015251 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015251.P9131588482668412686

`7*a(n-1)+21*a(n-2)-27*a(n-3)` with `a(0)=1, a(1)=7, a(2)=70`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015251

/-- `7*a(n-1)+21*a(n-2)-27*a(n-3)` -/
def P9131588482668412686.Spec : Prop :=
  ∀ n, P9131588482668412686.a n = A015251 (n + 2)

theorem P9131588482668412686.correct : P9131588482668412686.Spec := by
  intro n
  simp only [A015251, Nat.add_sub_cancel]

end A015251

/-! ## A015251.P5585839328252416775

`1/96*(2*(-1)^(n+2)*3^(n+2)-3+9^(n+2))`
-/

namespace A015251.P5585839328252416775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 96 * (2 * (-1) ^ (n + 2) * (3 ^ (n + 2) : ℤ) - 3 + (9 ^ (n + 2) : ℤ) : ℚ)

end

end A015251.P5585839328252416775

namespace A015251

/-- `1/96*(2*(-1)^(n+2)*3^(n+2)-3+9^(n+2))` -/
def P5585839328252416775.Spec : Prop :=
  ∀ n, P5585839328252416775.a n = (A015251 (n + 2) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5585839328252416775.correct : P5585839328252416775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A015251, Nat.add_sub_cancel, A015251.P5585839328252416775.a, A015251.P9131588482668412686.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A015251, Nat.add_sub_cancel, A015251.P5585839328252416775.a, A015251.P9131588482668412686.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015251

/-! ## A015251.P12933889759635638929

`∑[9^n-3*a(n-1)]` with `a(0)=1`
-/

namespace A015251.P12933889759635638929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (9 ^ n : ℤ) - 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015251.P12933889759635638929

namespace A015251

/-- `∑[9^n-3*a(n-1)]` -/
def P12933889759635638929.Spec : Prop :=
  ∀ n, P12933889759635638929.a n = A015251 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P12933889759635638929.correct : P12933889759635638929.Spec := by
  sequence_tactic Tactics.keepers_merged [A015251] [A015251.P12933889759635638929.f1, A015251.P12933889759635638929.a, A015251.P9131588482668412686.a] []

end A015251

/-! ## A015251.P11284385732799625955

`∑[∑[gcd(n+1, n)²*(-3)^n]*(-3)^n]`
-/

namespace A015251.P11284385732799625955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (n + 1) n ^ 2 : ℤ) * (-3) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (-3) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015251.P11284385732799625955

namespace A015251

/-- `∑[∑[gcd(n+1, n)²*(-3)^n]*(-3)^n]` -/
def P11284385732799625955.Spec : Prop :=
  ∀ n, P11284385732799625955.a n = A015251 (n + 2)

end A015251

/-! ## A015251.P14897558292773546980

`∑[A053535(n)]`
-/

namespace A015251.P14897558292773546980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015251.P14897558292773546980

namespace A015251

/-- `∑[A053535(n)]` -/
def P14897558292773546980.Spec : Prop :=
  ∀ n, P14897558292773546980.a n = A015251 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14897558292773546980.correct : P14897558292773546980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015251] [A015251.P14897558292773546980.f1, A015251.P14897558292773546980.a, A015251.P9131588482668412686.a] [A053535, A053535.P3138845531490569157.a]

end A015251

/-! ## A015251.P15282600060097180645

`A239577(2*n+1)/4`
-/

namespace A015251.P15282600060097180645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239577 (2 * n + 1) : ℚ) / 4

end

end A015251.P15282600060097180645

namespace A015251

/-- `A239577(2*n+1)/4` -/
def P15282600060097180645.Spec : Prop :=
  ∀ n, P15282600060097180645.a n = (A015251 (n + 2) : ℚ)

end A015251

/-! ## A015251.P4395857573534019940

`∑[A318609(2*(n+1))]/4`
-/

namespace A015251.P4395857573534019940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318609 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A015251.P4395857573534019940

namespace A015251

/-- `∑[A318609(2*(n+1))]/4` -/
def P4395857573534019940.Spec : Prop :=
  ∀ n, P4395857573534019940.a n = (A015251 (n + 2) : ℚ)

end A015251

/-! ## A015251.P867577958470537950

`C(ceil(A007051(n+2)/2), 2)/3`
-/

namespace A015251.P867577958470537950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose ⌈(A007051 (n + 2) : ℚ) / 2⌉.toNat 2 : ℚ) / 3

end

end A015251.P867577958470537950

namespace A015251

/-- `C(ceil(A007051(n+2)/2), 2)/3` -/
def P867577958470537950.Spec : Prop :=
  ∀ n, P867577958470537950.a n = (A015251 (n + 2) : ℚ)

end A015251

/-!
# A015252: Inverse of 1243rd cyclotomic polynomial.

The programs for A015252, there is no canonical definition to state claims against.
-/

/-! ## A015252.P16504341777338937414

`A015660(A160542(1+n)+A117648(n))`
-/

namespace A015252.P16504341777338937414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015660 (A160542 (1 + n) + A117648 n).toNat

end

end A015252.P16504341777338937414

/-! ## A015252.P15882117425555191358

`A014047(∑[A083206(n+1)²])`
-/

namespace A015252.P15882117425555191358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083206 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014047 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A015252.P15882117425555191358

/-! ## A015252.P190441689954951122

`1-∑[char[A007090(A187022(3*n+2))]]`
-/

namespace A015252.P190441689954951122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (A187022 (3 * n + 2)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A015252.P190441689954951122

/-! ## A015252.P11100220653471925464

`C(1+n, A371421(n+1))`
-/

namespace A015252.P11100220653471925464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) (A371421 (n + 1)).toNat

end

end A015252.P11100220653471925464

/-! ## A015252.P1987428289409235018

`A202022(A331443(n)+2)`
-/

namespace A015252.P1987428289409235018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202022 (A331443 n + 2).toNat

end

end A015252.P1987428289409235018

/-! ## A015252.P18404381910114145451

`A049084(2^A261585(n))`
-/

namespace A015252.P18404381910114145451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A261585 n : ℤ))).toNat

end

end A015252.P18404381910114145451

/-! ## A015252.P12993884190261007204

`A000010(A304777(n))%2`
-/

namespace A015252.P12993884190261007204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A304777 n).toNat) 2

end

end A015252.P12993884190261007204

/-! ## A015252.P14515035188705984037

`A016258(n*A092695(n))`
-/

namespace A015252.P14515035188705984037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016258 ((n : ℤ) * A092695 n).toNat

end

end A015252.P14515035188705984037

/-! ## A015252.P488746353400807551

`A010054(∑[∑[A107910(n)]])`
-/

namespace A015252.P488746353400807551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107910 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A015252.P488746353400807551

/-! ## A015252.P2504120041004960890

`C(A328682(n)², A326595(n))`
-/

namespace A015252.P2504120041004960890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A328682 n ^ 2).toNat (A326595 n).toNat

end

end A015252.P2504120041004960890

/-! ## A015252.P6685410794081912120

`C(A334546(n), ∑[A326629(n)])`
-/

namespace A015252.P6685410794081912120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326629 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A334546 n).toNat (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A015252.P6685410794081912120

/-! ## A015252.P16984893905381010505

`A121373(A054895(n+1)^3)`
-/

namespace A015252.P16984893905381010505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A054895 (n + 1) ^ 3).toNat

end

end A015252.P16984893905381010505

/-! ## A015252.P4317279977544057253

`C(A184199(n), A002088(A184199(n)))`
-/

namespace A015252.P4317279977544057253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A184199 n).toNat (A002088 (A184199 n).toNat).toNat

end

end A015252.P4317279977544057253

/-! ## A015252.P13956082098955713873

`C(A007953(A340571(n)), A340571(n))`
-/

namespace A015252.P13956082098955713873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007953 (A340571 n).toNat).toNat (A340571 n).toNat

end

end A015252.P13956082098955713873

/-! ## A015252.P16548576590662093445

`C(A007953(A026810(n)), A026810(n))`
-/

namespace A015252.P16548576590662093445
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007953 (A026810 n).toNat).toNat (A026810 n).toNat

end

end A015252.P16548576590662093445

/-! ## A015252.P1549273417772993470

`C(A100063(A326542(n)), A173924(n))`
-/

namespace A015252.P1549273417772993470
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A100063 (A326542 n).toNat).toNat (A173924 n).toNat

end

end A015252.P1549273417772993470

/-!
# A015253: Gaussian binomial coefficient [ n,2 ] for q = -4.

The programs for A015253, the canonical program `A015253.P12270279460550228126` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015253 has offset 2).

The definition of A015253 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015253.P12270279460550228126

`ogf(1/(1-13x-52x^2+64x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015253

/-- `ogf(1/(1-13x-52x^2+64x^3))` -/
def P12270279460550228126.Spec : Prop :=
  ∀ n, P12270279460550228126.a n = A015253 (n + 2)

theorem P12270279460550228126.correct : P12270279460550228126.Spec := by
  intro n
  simp only [A015253, Nat.add_sub_cancel]

end A015253

/-! ## A015253.P11646231004907227865

`1/75*((-4)^(n+2)-1)*(1-(-4)^(n+1))`
-/

namespace A015253.P11646231004907227865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 75 * ((-4) ^ (n + 2) - 1 : ℚ) * (1 - (-4) ^ (n + 1) : ℚ)

end

end A015253.P11646231004907227865

namespace A015253

/-- `1/75*((-4)^(n+2)-1)*(1-(-4)^(n+1))` -/
def P11646231004907227865.Spec : Prop :=
  ∀ n, P11646231004907227865.a n = (A015253 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11646231004907227865.correct : P11646231004907227865.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015253, Nat.add_sub_cancel, A015253.P11646231004907227865.a, A015253.P12270279460550228126.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015253

/-! ## A015253.P9662094381600949748

`∑[(4^n)²-4*a(n-1)]` with `a(0)=1`
-/

namespace A015253.P9662094381600949748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((4 ^ n) ^ 2 : ℤ) - 4 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015253.P9662094381600949748

namespace A015253

/-- `∑[(4^n)²-4*a(n-1)]` -/
def P9662094381600949748.Spec : Prop :=
  ∀ n, P9662094381600949748.a n = A015253 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P9662094381600949748.correct : P9662094381600949748.Spec := by
  sequence_tactic Tactics.keepers_merged [A015253] [A015253.P9662094381600949748.f1, A015253.P9662094381600949748.a, A015253.P12270279460550228126.a] []

end A015253

/-! ## A015253.P14248409536943452654

`A131865(n)-4*a(n-1)` with `a(0)=1`
-/

namespace A015253.P14248409536943452654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A131865 n - 4 * a (n - 1)

end

end A015253.P14248409536943452654

namespace A015253

/-- `A131865(n)-4*a(n-1)` -/
def P14248409536943452654.Spec : Prop :=
  ∀ n, P14248409536943452654.a n = A015253 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14248409536943452654.correct : P14248409536943452654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015253] [A015253.P14248409536943452654.a, A015253.P12270279460550228126.a] [A131865, A131865.P2415271176131871089.a]

end A015253

/-! ## A015253.P10207970092516794383

`A033114(2*n+1)-(a(n-1)+3*or(1, a(n-1)))` with `a(0)=1`
-/

namespace A015253.P10207970092516794383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A033114 (2 * n + 1) - (a (n - 1) + 3 * Int.lor 1 (a (n - 1)))

end

end A015253.P10207970092516794383

namespace A015253

/-- `A033114(2*n+1)-(a(n-1)+3*or(1, a(n-1)))` -/
def P10207970092516794383.Spec : Prop :=
  ∀ n, P10207970092516794383.a n = A015253 (n + 2)

end A015253

/-!
# A015254: Inverse of 1245th cyclotomic polynomial.

The programs for A015254, there is no canonical definition to state claims against.
-/

/-! ## A015254.P1222652381643376809

`A014560(∑[A305182(n+1)])*A014564(n)`
-/

namespace A015254.P1222652381643376809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014560 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A014564 n

end

end A015254.P1222652381643376809

/-! ## A015254.P16693677298991123505

`A014620(A224517(n+1)-1)*A014624(n)`
-/

namespace A015254.P16693677298991123505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014620 (A224517 (n + 1) - 1).toNat * A014624 n

end

end A015254.P16693677298991123505

/-! ## A015254.P17952529554525870954

`A014620(A014670(n+1-row(n)))*A014624(n)`
-/

namespace A015254.P17952529554525870954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014620 (A014670 (n + 1 - SequenceMachineLib.triRow n)).toNat * A014624 n

end

end A015254.P17952529554525870954

/-! ## A015254.P4410946681096278867

`A015343(or(A167764(n+1), A330180(2*n+5)))`
-/

namespace A015254.P4410946681096278867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015343 (Int.lor (A167764 (n + 1)) (A330180 (2 * n + 5))).toNat

end

end A015254.P4410946681096278867

/-! ## A015254.P11375914876442030998

`A014562(A174066(n+1)*A261358(n+2))*A014564(n)`
-/

namespace A015254.P11375914876442030998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014562 (A174066 (n + 1) * A261358 (n + 2)).toNat * A014564 n

end

end A015254.P11375914876442030998

/-! ## A015254.P13265758428828822069

`A014560(A000041(n)-A395687(n))*A014564(n)`
-/

namespace A015254.P13265758428828822069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014560 (A000041 n - A395687 n).toNat * A014564 n

end

end A015254.P13265758428828822069

/-! ## A015254.P4526722109714088102

`A014560(A397939(n)-A395687(n))*A014564(n)`
-/

namespace A015254.P4526722109714088102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014560 (A397939 n - A395687 n).toNat * A014564 n

end

end A015254.P4526722109714088102

/-! ## A015254.P4782104710569440201

`A014560(A000607(n))*A014564(n)`
-/

namespace A015254.P4782104710569440201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014560 (A000607 n).toNat * A014564 n

end

end A015254.P4782104710569440201

/-! ## A015254.P17821432962696424866

`A014294(n)*A014308(A326027(n))`
-/

namespace A015254.P17821432962696424866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014294 n * A014308 (A326027 n).toNat

end

end A015254.P17821432962696424866

/-! ## A015254.P11468314664112402213

`(A377131(n+1)-A015779(n))*A015807(3*n+1)`
-/

namespace A015254.P11468314664112402213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A377131 (n + 1) - A015779 n) * A015807 (3 * n + 1)

end

end A015254.P11468314664112402213

/-!
# A015255: Gaussian binomial coefficient [ n,2 ] for q = -5.

The programs for A015255, the canonical program `A015255.P14083325267661454743` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015255 has offset 2).

The definition of A015255 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015255.P6959114415851891994

`ogf(1/(1-21x-105x^2+125x^3))`
-/

namespace A015255.P6959114415851891994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -21, -105, 125] n

end

end A015255.P6959114415851891994

namespace A015255

/-- `ogf(1/(1-21x-105x^2+125x^3))` -/
def P6959114415851891994.Spec : Prop :=
  ∀ n, P6959114415851891994.a n = A015255 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P6959114415851891994.correct : P6959114415851891994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015255, Nat.add_sub_cancel, A015255.P6959114415851891994.a, A015255.P14083325267661454743.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A015255

/-! ## A015255.P14458494213065776181

`1/144*((-5)^(n+2)-1)*(1-(-5)^(n+1))`
-/

namespace A015255.P14458494213065776181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 144 * ((-5) ^ (n + 2) - 1 : ℚ) * (1 - (-5) ^ (n + 1) : ℚ)

end

end A015255.P14458494213065776181

namespace A015255

/-- `1/144*((-5)^(n+2)-1)*(1-(-5)^(n+1))` -/
def P14458494213065776181.Spec : Prop :=
  ∀ n, P14458494213065776181.a n = (A015255 (n + 2) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14458494213065776181.correct : P14458494213065776181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A015255, Nat.add_sub_cancel, A015255.P14458494213065776181.a, A015255.P14083325267661454743.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A015255, Nat.add_sub_cancel, A015255.P14458494213065776181.a, A015255.P14083325267661454743.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A015255

/-! ## A015255.P14083325267661454743

`21*a(n-1)+105*a(n-2)-125*a(n-3)` with `a(0)=1, a(1)=21, a(2)=546`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015255

/-- `21*a(n-1)+105*a(n-2)-125*a(n-3)` -/
def P14083325267661454743.Spec : Prop :=
  ∀ n, P14083325267661454743.a n = A015255 (n + 2)

theorem P14083325267661454743.correct : P14083325267661454743.Spec := by
  intro n
  simp only [A015255, Nat.add_sub_cancel]

end A015255

/-! ## A015255.P9934514138750434571

`∑[(5^n)²-5*a(n-1)]` with `a(0)=1`
-/

namespace A015255.P9934514138750434571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((5 ^ n) ^ 2 : ℤ) - 5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015255.P9934514138750434571

namespace A015255

/-- `∑[(5^n)²-5*a(n-1)]` -/
def P9934514138750434571.Spec : Prop :=
  ∀ n, P9934514138750434571.a n = A015255 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P9934514138750434571.correct : P9934514138750434571.Spec := by
  sequence_tactic Tactics.keepers_merged [A015255] [A015255.P9934514138750434571.f1, A015255.P9934514138750434571.a, A015255.P14083325267661454743.a] []

end A015255

/-! ## A015255.P3417765656046599456

`A015113(∑[n+2]+3)`
-/

namespace A015255.P3417765656046599456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015113 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015255.P3417765656046599456

namespace A015255

/-- `A015113(∑[n+2]+3)` -/
def P3417765656046599456.Spec : Prop :=
  ∀ n, P3417765656046599456.a n = A015255 (n + 2)

end A015255

/-!
# A015256: Inverse of 1247th cyclotomic polynomial.

The programs for A015256, there is no canonical definition to state claims against.
-/

/-! ## A015256.P7434628934902998266

`A015466(lt[A015444(n), A265274(n+3)])`
-/

namespace A015256.P7434628934902998266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015444 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265274 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015466 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015256.P7434628934902998266

/-! ## A015256.P14999143341089213167

`A014152(A175857(1+n)-n)`
-/

namespace A015256.P14999143341089213167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014152 (A175857 (1 + n) - (n : ℤ)).toNat

end

end A015256.P14999143341089213167

/-! ## A015256.P4658610391126386677

`A015970(A179439(n+1)-A035232(n+1))`
-/

namespace A015256.P4658610391126386677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A179439 (n + 1) - A035232 (n + 1)).toNat

end

end A015256.P4658610391126386677

/-! ## A015256.P3700570149750952206

`A015970(A351290(1+n)+5)`
-/

namespace A015256.P3700570149750952206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A351290 (1 + n) + 5).toNat

end

end A015256.P3700570149750952206

/-! ## A015256.P14260586941201363910

`A015970(A325368(n+1))`
-/

namespace A015256.P14260586941201363910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A325368 (n + 1)).toNat

end

end A015256.P14260586941201363910

/-!
# A015257: Gaussian binomial coefficient [ n,2 ] for q = -6.

The programs for A015257, the canonical program `A015257.P8922364341509898357` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015257 has offset 2).

The definition of A015257 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015257.P8922364341509898357

`ogf(1/(1-31x-186x^2+216x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015257

/-- `ogf(1/(1-31x-186x^2+216x^3))` -/
def P8922364341509898357.Spec : Prop :=
  ∀ n, P8922364341509898357.a n = A015257 (n + 2)

theorem P8922364341509898357.correct : P8922364341509898357.Spec := by
  intro n
  simp only [A015257, Nat.add_sub_cancel]

end A015257

/-! ## A015257.P4898948570017994776

`1/245*((-6)^(n+2)-1)*(1-(-6)^(n+1))`
-/

namespace A015257.P4898948570017994776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 245 * ((-6) ^ (n + 2) - 1 : ℚ) * (1 - (-6) ^ (n + 1) : ℚ)

end

end A015257.P4898948570017994776

namespace A015257

/-- `1/245*((-6)^(n+2)-1)*(1-(-6)^(n+1))` -/
def P4898948570017994776.Spec : Prop :=
  ∀ n, P4898948570017994776.a n = (A015257 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4898948570017994776.correct : P4898948570017994776.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015257, Nat.add_sub_cancel, A015257.P4898948570017994776.a, A015257.P8922364341509898357.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015257

/-! ## A015257.P1556558015454833158

`∑[lcm(6^n, A014987(n+1))]`
-/

namespace A015257.P1556558015454833158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (6 ^ n : ℤ) (A014987 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015257.P1556558015454833158

namespace A015257

/-- `∑[lcm(6^n, A014987(n+1))]` -/
def P1556558015454833158.Spec : Prop :=
  ∀ n, (P1556558015454833158.a n : ℤ) = A015257 (n + 2)

end A015257

/-! ## A015257.P17280137462999582867

`∑[A015540(n+1)*A000400(n)]`
-/

namespace A015257.P17280137462999582867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015540 (n + 1) * A000400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015257.P17280137462999582867

namespace A015257

/-- `∑[A015540(n+1)*A000400(n)]` -/
def P17280137462999582867.Spec : Prop :=
  ∀ n, P17280137462999582867.a n = A015257 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17280137462999582867.correct : P17280137462999582867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015257] [A015257.P17280137462999582867.f1, A015257.P17280137462999582867.a, A015257.P8922364341509898357.a] [A000400, A000400.P10889281521385558416.a, A015540, A015540.P6424508890208897512.a]

end A015257

/-! ## A015257.P11370462938824762864

`∑[A092165(n+1)/2*A000400(n)]`
-/

namespace A015257.P11370462938824762864
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092165 (n + 1) : ℚ) / 2 * (A000400 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015257.P11370462938824762864

namespace A015257

/-- `∑[A092165(n+1)/2*A000400(n)]` -/
def P11370462938824762864.Spec : Prop :=
  ∀ n, P11370462938824762864.a n = (A015257 (n + 2) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11370462938824762864.correct : P11370462938824762864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015257] [A015257.P11370462938824762864.f1, A015257.P11370462938824762864.a, A015257.P8922364341509898357.a] [A000400, A000400.P10889281521385558416.a, A092165, A092165.P9260798533044663786.a]

end A015257

/-! ## A015257.P5131879463461117026

`∑[(A000400(n)-A015540(n))*A000400(n)]`
-/

namespace A015257.P5131879463461117026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000400 n - A015540 n) * A000400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015257.P5131879463461117026

namespace A015257

/-- `∑[(A000400(n)-A015540(n))*A000400(n)]` -/
def P5131879463461117026.Spec : Prop :=
  ∀ n, P5131879463461117026.a n = A015257 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5131879463461117026.correct : P5131879463461117026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015257] [A015257.P5131879463461117026.f1, A015257.P5131879463461117026.a, A015257.P8922364341509898357.a] [A000400, A000400.P10889281521385558416.a, A015540, A015540.P6424508890208897512.a]

end A015257

/-!
# A015258: Gaussian binomial coefficient [ n,2 ] for q = -7.

The programs for A015258, the canonical program `A015258.P4420025281558229876` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015258 has offset 2).

The definition of A015258 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015258.P4420025281558229876

`ogf(1/(1-43x-301x^2+343x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015258

/-- `ogf(1/(1-43x-301x^2+343x^3))` -/
def P4420025281558229876.Spec : Prop :=
  ∀ n, P4420025281558229876.a n = A015258 (n + 2)

theorem P4420025281558229876.correct : P4420025281558229876.Spec := by
  intro n
  simp only [A015258, Nat.add_sub_cancel]

end A015258

/-! ## A015258.P6486345542601277711

`∑[abs(∑[(-7)^n])*7^n]`
-/

namespace A015258.P6486345542601277711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-7) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j| * (7 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015258.P6486345542601277711

namespace A015258

/-- `∑[abs(∑[(-7)^n])*7^n]` -/
def P6486345542601277711.Spec : Prop :=
  ∀ n, P6486345542601277711.a n = A015258 (n + 2)

end A015258

/-! ## A015258.P14795764180505210017

`A015117(∑[n+2]+3)`
-/

namespace A015258.P14795764180505210017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015117 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015258.P14795764180505210017

namespace A015258

/-- `A015117(∑[n+2]+3)` -/
def P14795764180505210017.Spec : Prop :=
  ∀ n, P14795764180505210017.a n = A015258 (n + 2)

end A015258

/-! ## A015258.P10707768737707888713

`record[gcd(A015117(n+2), A090181(n))]`
-/

namespace A015258.P10707768737707888713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A015117 (n + 2)) (A090181 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015258.P10707768737707888713

namespace A015258

/-- `record[gcd(A015117(n+2), A090181(n))]` -/
def P10707768737707888713.Spec : Prop :=
  ∀ n, (P10707768737707888713.a n : ℤ) = A015258 (n + 2)

end A015258

/-! ## A015258.P10945378076716095458

`record[A015117(A152948(A344180(n)))]`
-/

namespace A015258.P10945378076716095458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015117 (A152948 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015258.P10945378076716095458

namespace A015258

/-- `record[A015117(A152948(A344180(n)))]` -/
def P10945378076716095458.Spec : Prop :=
  ∀ n, P10945378076716095458.a n = A015258 (n + 2)

end A015258

/-!
# A015259: Gaussian binomial coefficient [ n,2 ] for q = -8.

The programs for A015259, the canonical program `A015259.P873245178720241513` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015259 has offset 2).

The definition of A015259 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015259.P873245178720241513

`ogf(1/(1-57x-456x^2+512x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015259

/-- `ogf(1/(1-57x-456x^2+512x^3))` -/
def P873245178720241513.Spec : Prop :=
  ∀ n, P873245178720241513.a n = A015259 (n + 2)

theorem P873245178720241513.correct : P873245178720241513.Spec := by
  intro n
  simp only [A015259, Nat.add_sub_cancel]

end A015259

/-! ## A015259.P10208979025844071932

`1/567*((-8)^(n+2)-1)*(1-(-8)^(n+1))`
-/

namespace A015259.P10208979025844071932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 567 * ((-8) ^ (n + 2) - 1 : ℚ) * (1 - (-8) ^ (n + 1) : ℚ)

end

end A015259.P10208979025844071932

namespace A015259

/-- `1/567*((-8)^(n+2)-1)*(1-(-8)^(n+1))` -/
def P10208979025844071932.Spec : Prop :=
  ∀ n, P10208979025844071932.a n = (A015259 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10208979025844071932.correct : P10208979025844071932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015259, Nat.add_sub_cancel, A015259.P10208979025844071932.a, A015259.P873245178720241513.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015259

/-! ## A015259.P18185132292015403949

`A015118(∑[n+2]+3)`
-/

namespace A015259.P18185132292015403949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015118 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015259.P18185132292015403949

namespace A015259

/-- `A015118(∑[n+2]+3)` -/
def P18185132292015403949.Spec : Prop :=
  ∀ n, P18185132292015403949.a n = A015259 (n + 2)

end A015259

/-! ## A015259.P7981868177580332505

`record[A015118(n+2)/A015118(n)]`
-/

namespace A015259.P7981868177580332505
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015118 (n + 2) : ℚ) / (A015118 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015259.P7981868177580332505

namespace A015259

/-- `record[A015118(n+2)/A015118(n)]` -/
def P7981868177580332505.Spec : Prop :=
  ∀ n, P7981868177580332505.a n = (A015259 (n + 2) : ℚ)

end A015259

/-! ## A015259.P8194232193164963657

`record[A010054(n+3)*A015118(n)]`
-/

namespace A015259.P8194232193164963657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 3) * A015118 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015259.P8194232193164963657

namespace A015259

/-- `record[A010054(n+3)*A015118(n)]` -/
def P8194232193164963657.Spec : Prop :=
  ∀ n, P8194232193164963657.a n = A015259 (n + 2)

end A015259

/-!
# A015260: Gaussian binomial coefficient [ n,2 ] for q = -9.

The programs for A015260, the canonical program `A015260.P11795435215258428301` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015260 has offset 2).

The definition of A015260 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015260.P11795435215258428301

`ogf(1/(1-73x-657x^2+729x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015260

/-- `ogf(1/(1-73x-657x^2+729x^3))` -/
def P11795435215258428301.Spec : Prop :=
  ∀ n, P11795435215258428301.a n = A015260 (n + 2)

theorem P11795435215258428301.correct : P11795435215258428301.Spec := by
  intro n
  simp only [A015260, Nat.add_sub_cancel]

end A015260

/-! ## A015260.P12000648492886936725

`1/800*((-9)^(n+2)-1)*(1-(-9)^(n+1))`
-/

namespace A015260.P12000648492886936725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 800 * ((-9) ^ (n + 2) - 1 : ℚ) * (1 - (-9) ^ (n + 1) : ℚ)

end

end A015260.P12000648492886936725

namespace A015260

/-- `1/800*((-9)^(n+2)-1)*(1-(-9)^(n+1))` -/
def P12000648492886936725.Spec : Prop :=
  ∀ n, P12000648492886936725.a n = (A015260 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12000648492886936725.correct : P12000648492886936725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015260, Nat.add_sub_cancel, A015260.P12000648492886936725.a, A015260.P11795435215258428301.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015260

/-! ## A015260.P1637823900775012812

`A015121(∑[n+2]+3)`
-/

namespace A015260.P1637823900775012812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015121 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015260.P1637823900775012812

namespace A015260

/-- `A015121(∑[n+2]+3)` -/
def P1637823900775012812.Spec : Prop :=
  ∀ n, P1637823900775012812.a n = A015260 (n + 2)

end A015260

/-! ## A015260.P13800279567394200750

`record[A015121(n)/A015124(n+2)]`
-/

namespace A015260.P13800279567394200750
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015121 n : ℚ) / (A015124 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015260.P13800279567394200750

namespace A015260

/-- `record[A015121(n)/A015124(n+2)]` -/
def P13800279567394200750.Spec : Prop :=
  ∀ n, P13800279567394200750.a n = (A015260 (n + 2) : ℚ)

end A015260

/-! ## A015260.P4448965426263906309

`A015121(A340266(n+1))^A001221(A000079(n))`
-/

namespace A015260.P4448965426263906309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015121 (A340266 (n + 1)).toNat : ℚ) ^ (A001221 (A000079 n).toNat : ℤ)

end

end A015260.P4448965426263906309

namespace A015260

/-- `A015121(A340266(n+1))^A001221(A000079(n))` -/
def P4448965426263906309.Spec : Prop :=
  ∀ n, P4448965426263906309.a n = (A015260 (n + 2) : ℚ)

end A015260

/-!
# A015261: Gaussian binomial coefficient [ n,2 ] for q = -10.

The programs for A015261, the canonical program `A015261.P6817122035775423470` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015261 has offset 2).

The definition of A015261 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015261.P6817122035775423470

`ogf(1/(1-91x-910x^2+1000x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015261

/-- `ogf(1/(1-91x-910x^2+1000x^3))` -/
def P6817122035775423470.Spec : Prop :=
  ∀ n, P6817122035775423470.a n = A015261 (n + 2)

theorem P6817122035775423470.correct : P6817122035775423470.Spec := by
  intro n
  simp only [A015261, Nat.add_sub_cancel]

end A015261

/-! ## A015261.P17213956160206605767

`∑[(-10)^n*∑[(-10)^n]]`
-/

namespace A015261.P17213956160206605767
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-10) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-10) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015261.P17213956160206605767

namespace A015261

/-- `∑[(-10)^n*∑[(-10)^n]]` -/
def P17213956160206605767.Spec : Prop :=
  ∀ n, P17213956160206605767.a n = A015261 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P17213956160206605767.correct : P17213956160206605767.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015261, Nat.add_sub_cancel, A015261.P17213956160206605767.f2, A015261.P17213956160206605767.f1, A015261.P17213956160206605767.a, A015261.P6817122035775423470.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A015261

/-! ## A015261.P7131679520419666770

`A147759(2*(n+1))/11`
-/

namespace A015261.P7131679520419666770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147759 (2 * (n + 1)) : ℚ) / 11

end

end A015261.P7131679520419666770

namespace A015261

/-- `A147759(2*(n+1))/11` -/
def P7131679520419666770.Spec : Prop :=
  ∀ n, P7131679520419666770.a n = (A015261 (n + 2) : ℚ)

end A015261

/-! ## A015261.P15550832542422989867

`A094028(n)-10*a(n-1)` with `a(0)=1`
-/

namespace A015261.P15550832542422989867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A094028 n - 10 * a (n - 1)

end

end A015261.P15550832542422989867

namespace A015261

/-- `A094028(n)-10*a(n-1)` -/
def P15550832542422989867.Spec : Prop :=
  ∀ n, P15550832542422989867.a n = A015261 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15550832542422989867.correct : P15550832542422989867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015261] [A015261.P15550832542422989867.a, A015261.P6817122035775423470.a] [A094028, A094028.P8051889793332933671.a]

end A015261

/-! ## A015261.P14135473154354192545

`A015123(∑[n+2]+3)`
-/

namespace A015261.P14135473154354192545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015123 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015261.P14135473154354192545

namespace A015261

/-- `A015123(∑[n+2]+3)` -/
def P14135473154354192545.Spec : Prop :=
  ∀ n, P14135473154354192545.a n = A015261 (n + 2)

end A015261

/-!
# A015262: Gaussian binomial coefficient [ n,2 ] for q = -11.

The programs for A015262, there is no canonical definition to state claims against.
-/

/-! ## A015262.P4270741242538870794

`A015124(∑[n+2]+3)`
-/

namespace A015262.P4270741242538870794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015124 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015262.P4270741242538870794

/-! ## A015262.P11331513000738435514

`record[ratio[A015124(A028242(n))]]`
-/

namespace A015262.P11331513000738435514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015124 (A028242 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015262.P11331513000738435514

/-! ## A015262.P5996618947863440778

`record[A015124(n+2)/A015117(n)]`
-/

namespace A015262.P5996618947863440778
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015124 (n + 2) : ℚ) / (A015117 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015262.P5996618947863440778

/-! ## A015262.P11808219756050357716

`record[A015124(n+2)/A015118(n)]`
-/

namespace A015262.P11808219756050357716
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015124 (n + 2) : ℚ) / (A015118 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015262.P11808219756050357716

/-! ## A015262.P12209983705662604746

`record[A015124(n+2)/A015121(n)]`
-/

namespace A015262.P12209983705662604746
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015124 (n + 2) : ℚ) / (A015121 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015262.P12209983705662604746

/-!
# A015263: Inverse of 1254th cyclotomic polynomial.

The programs for A015263, there is no canonical definition to state claims against.
-/

/-! ## A015263.P18041255939300309471

`A014636(n)*A033999(n)`
-/

namespace A015263.P18041255939300309471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014636 n * A033999 n

end

end A015263.P18041255939300309471

/-! ## A015263.P4712661485448436996

`A014636(n)/A033999(n)%A282625(A180634(n+3))`
-/

namespace A015263.P4712661485448436996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014636 n : ℚ) / (Int.tmod (A033999 n) (A282625 (A180634 (n + 3)).toNat) : ℚ)

end

end A015263.P4712661485448436996

/-! ## A015263.P4697414725378170234

`A016331(2*n)+A014998(n+4)-1`
-/

namespace A015263.P4697414725378170234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016331 (2 * n) + (A014998 (n + 4) - 1)

end

end A015263.P4697414725378170234

/-! ## A015263.P6257549639553971174

`A000494((n+1)%A399857(2*n+5))`
-/

namespace A015263.P6257549639553971174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000494 (Int.tmod (n + 1 : ℤ) (A399857 (2 * n + 5))).toNat

end

end A015263.P6257549639553971174

/-! ## A015263.P14658627214158246984

`A000494(A351374(n+1))`
-/

namespace A015263.P14658627214158246984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000494 (A351374 (n + 1)).toNat

end

end A015263.P14658627214158246984

/-!
# A015264: Gaussian binomial coefficient [ n,2 ] for q = -12.

The programs for A015264, there is no canonical definition to state claims against.
-/

/-! ## A015264.P6049634389703265121

`A015125(∑[n+2]+3)`
-/

namespace A015264.P6049634389703265121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015125 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015264.P6049634389703265121

/-! ## A015264.P6919661513314184183

`record[A015125(n+2)/A015121(n)]`
-/

namespace A015264.P6919661513314184183
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015125 (n + 2) : ℚ) / (A015121 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015264.P6919661513314184183

/-! ## A015264.P5215344210790898446

`gcd(A015125(A340266(n+1)), A151933(n))`
-/

namespace A015264.P5215344210790898446
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A015125 (A340266 (n + 1)).toNat) (A151933 n)

end

end A015264.P5215344210790898446

/-! ## A015264.P10241162933877561639

`A015125(A340266(n+1))^A057428(n)²`
-/

namespace A015264.P10241162933877561639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015125 (A340266 (n + 1)).toNat : ℚ) ^ (A057428 n ^ 2 : ℤ)

end

end A015264.P10241162933877561639

/-! ## A015264.P5933479325356522760

`A015125(A340266(n+1))^A052409(n²+1)`
-/

namespace A015264.P5933479325356522760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015125 (A340266 (n + 1)).toNat : ℚ) ^ (A052409 (n ^ 2 + 1) : ℤ)

end

end A015264.P5933479325356522760

/-!
# A015265: Gaussian binomial coefficient [ n,2 ] for q = -13.

The programs for A015265, there is no canonical definition to state claims against.
-/

/-! ## A015265.P8813660121015253197

`∑[lcm(13^n, A015000(n+1))]`
-/

namespace A015265.P8813660121015253197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (13 ^ n : ℤ) (A015000 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015265.P8813660121015253197

/-! ## A015265.P3726449270825685164

`A015129(∑[n+2]+3)`
-/

namespace A015265.P3726449270825685164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015129 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A015265.P3726449270825685164

/-! ## A015265.P6759660601413424776

`record[A015129(n+2)/A015129(n)]`
-/

namespace A015265.P6759660601413424776
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015129 (n + 2) : ℚ) / (A015129 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015265.P6759660601413424776

/-! ## A015265.P18124395630038196508

`gcd(A015129(A340266(n+1)), A151933(n))`
-/

namespace A015265.P18124395630038196508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A015129 (A340266 (n + 1)).toNat) (A151933 n)

end

end A015265.P18124395630038196508

/-!
# A015266: Gaussian binomial coefficient [ n,3 ] for q = -2.

The programs for A015266, the canonical program `A015266.P9305860295557129127` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015266 has offset 3).

The definition of A015266 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015266.P9305860295557129127

`ogf(1/(1+5x-30x^2-40x^3+64x^4))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015266

/-- `ogf(1/(1+5x-30x^2-40x^3+64x^4))` -/
def P9305860295557129127.Spec : Prop :=
  ∀ n, P9305860295557129127.a n = A015266 (n + 3)

theorem P9305860295557129127.correct : P9305860295557129127.Spec := by
  intro n
  simp only [A015266, Nat.add_sub_cancel]

end A015266

/-! ## A015266.P16505525845745346999

`1/81*(24*4^n-6*(-2)^n+64*(-8)^n-1)`
-/

namespace A015266.P16505525845745346999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 81 * ((24 * 4 ^ n : ℤ) - 6 * (-2) ^ n + 64 * (-8) ^ n - 1 : ℚ)

end

end A015266.P16505525845745346999

namespace A015266

/-- `1/81*(24*4^n-6*(-2)^n+64*(-8)^n-1)` -/
def P16505525845745346999.Spec : Prop :=
  ∀ n, P16505525845745346999.a n = (A015266 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16505525845745346999.correct : P16505525845745346999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A015266, Nat.add_sub_cancel, A015266.P16505525845745346999.a, A015266.P9305860295557129127.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A015266

/-! ## A015266.P16476568369054578510

`∑[A077925(n)*A246036(n)]`
-/

namespace A015266.P16476568369054578510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077925 n * A246036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015266.P16476568369054578510

namespace A015266

/-- `∑[A077925(n)*A246036(n)]` -/
def P16476568369054578510.Spec : Prop :=
  ∀ n, P16476568369054578510.a n = A015266 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16476568369054578510.correct : P16476568369054578510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015266] [A015266.P16476568369054578510.f1, A015266.P16476568369054578510.a, A015266.P9305860295557129127.a] [A077925, A077925.P10800266129172453191.a, A246036, A246036.P8834025741473159891.a]

end A015266

/-! ## A015266.P15249335432592771556

`∑[A084175(n)+A014990(n+1)]`
-/

namespace A015266.P15249335432592771556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084175 n + A014990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015266.P15249335432592771556

namespace A015266

/-- `∑[A084175(n)+A014990(n+1)]` -/
def P15249335432592771556.Spec : Prop :=
  ∀ n, P15249335432592771556.a n = A015266 (n + 3)

end A015266

/-! ## A015266.P1546525189809291621

`∑[A015249(n+2)*A122803(n)]`
-/

namespace A015266.P1546525189809291621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015249 (n + 2) * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015266.P1546525189809291621

namespace A015266

/-- `∑[A015249(n+2)*A122803(n)]` -/
def P1546525189809291621.Spec : Prop :=
  ∀ n, P1546525189809291621.a n = A015266 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1546525189809291621.correct : P1546525189809291621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A015266] [A015266.P1546525189809291621.f1, A015266.P1546525189809291621.a, A015266.P9305860295557129127.a] [A015249, A015249.P17924201556753377497.a, A122803, A122803.P220057073400853330.a]

end A015266

/-! ## A015266.P1102783729760681271

`A334908(n)/(A140966(n)-A140966(n+1))`
-/

namespace A015266.P1102783729760681271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334908 n : ℚ) / (A140966 n - A140966 (n + 1) : ℚ)

end

end A015266.P1102783729760681271

namespace A015266

/-- `A334908(n)/(A140966(n)-A140966(n+1))` -/
def P1102783729760681271.Spec : Prop :=
  ∀ n, P1102783729760681271.a n = (A015266 (n + 3) : ℚ)

end A015266

/-!
# A015267: Inverse of 1258th cyclotomic polynomial.

The programs for A015267, there is no canonical definition to state claims against.
-/

/-! ## A015267.P12489548581598911706

`A014638(n)*(-1)^n`
-/

namespace A015267.P12489548581598911706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014638 n * (-1) ^ n

end

end A015267.P12489548581598911706

/-! ## A015267.P558528433004491818

`A014638(n)/A033999(n)^A226810(n+1)`
-/

namespace A015267.P558528433004491818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014638 n : ℚ) / (A033999 n : ℚ) ^ (A226810 (n + 1) : ℤ)

end

end A015267.P558528433004491818

/-! ## A015267.P17732750573706054857

`A016083(A370132(1+n))`
-/

namespace A015267.P17732750573706054857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016083 (A370132 (1 + n)).toNat

end

end A015267.P17732750573706054857

/-! ## A015267.P1296810388303888865

`A015403(A175427(n+1))`
-/

namespace A015267.P1296810388303888865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015403 (A175427 (n + 1)).toNat

end

end A015267.P1296810388303888865

/-!
# A015268: Gaussian binomial coefficient [ n,3 ] for q = -3.

The programs for A015268, the canonical program `A015268.P12430955773620493512` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A015268 has offset 3).

The definition of A015268 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A015268.P12430955773620493512

`ogf(1/(1+20x-210x^2-540x^3+729x^4))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A015268

/-- `ogf(1/(1+20x-210x^2-540x^3+729x^4))` -/
def P12430955773620493512.Spec : Prop :=
  ∀ n, P12430955773620493512.a n = A015268 (n + 3)

theorem P12430955773620493512.correct : P12430955773620493512.Spec := by
  intro n
  simp only [A015268, Nat.add_sub_cancel]

end A015268

/-! ## A015268.P14336248039014851938

`A015110(A167614(n+2))`
-/

namespace A015268.P14336248039014851938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015110 (A167614 (n + 2)).toNat

end

end A015268.P14336248039014851938

namespace A015268

/-- `A015110(A167614(n+2))` -/
def P14336248039014851938.Spec : Prop :=
  ∀ n, P14336248039014851938.a n = A015268 (n + 3)

end A015268

/-!
# A015269: Inverse of 1260th cyclotomic polynomial.

The programs for A015269, there is no canonical definition to state claims against.
-/

/-! ## A015269.P15793098582396754852

`A014849(round(2*n/3))`
-/

namespace A015269.P15793098582396754852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014849 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A015269.P15793098582396754852

/-! ## A015269.P11299009847862492158

`A014639(A001281(n))`
-/

namespace A015269.P11299009847862492158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014639 (A001281 n).toNat

end

end A015269.P11299009847862492158

/-! ## A015269.P6838276299907190457

`A015059(A090168(n))`
-/

namespace A015269.P6838276299907190457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015059 (A090168 n).toNat

end

end A015269.P6838276299907190457

/-! ## A015269.P2026510424161767807

`A014429(A390310(n))`
-/

namespace A015269.P2026510424161767807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014429 (A390310 n).toNat

end

end A015269.P2026510424161767807

/-! ## A015269.P6367845425158079731

`A015689(A004773(n))`
-/

namespace A015269.P6367845425158079731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015689 (A004773 n).toNat

end

end A015269.P6367845425158079731

/-! ## A015269.P3270713653810042902

`A015899(A006368(n))`
-/

namespace A015269.P3270713653810042902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 (A006368 n).toNat

end

end A015269.P3270713653810042902

/-!
# A015270: Inverse of 1261st cyclotomic polynomial.

The programs for A015270, there is no canonical definition to state claims against.
-/

/-! ## A015270.P9676925608867311814

`A015322(lt[A333782(n+2), A171275(2*(n+1))])`
-/

namespace A015270.P9676925608867311814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333782 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171275 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015322 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015270.P9676925608867311814

/-! ## A015270.P10318648899048375994

`1-∑[char[A351291(A016246(n))]]`
-/

namespace A015270.P10318648899048375994
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351291 (A016246 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A015270.P10318648899048375994

/-! ## A015270.P16868465961792229889

`1-∑[char[A250069(A341459(n)+18)+1]]`
-/

namespace A015270.P16868465961792229889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250069 (A341459 n + 18).toNat + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A015270.P16868465961792229889

/-! ## A015270.P7264846961525030892

`C(2, A326547(8+n))`
-/

namespace A015270.P7264846961525030892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A326547 (8 + n)).toNat

end

end A015270.P7264846961525030892

/-! ## A015270.P12383357436549427396

`C(n, comp[A373675(3*n+1)])`
-/

namespace A015270.P12383357436549427396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373675 (3 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A015270.P12383357436549427396

/-! ## A015270.P5895985719668083303

`(n+1-A178864(n))*a(n-1)` with `a(0)=1`
-/

namespace A015270.P5895985719668083303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1 : ℤ) - A178864 n) * a (n - 1)

end

end A015270.P5895985719668083303

/-! ## A015270.P8935498267200152913

`C(2, A337482(A101402(n)))`
-/

namespace A015270.P8935498267200152913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A337482 (A101402 n).toNat).toNat

end

end A015270.P8935498267200152913

/-! ## A015270.P2532674307706175024

`A000007(C(A091226(n), 5))`
-/

namespace A015270.P2532674307706175024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose (A091226 n).toNat 5)

end

end A015270.P2532674307706175024

/-! ## A015270.P3461550858497673025

`A202022(A102363(n)-n)`
-/

namespace A015270.P3461550858497673025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202022 (A102363 n - (n : ℤ)).toNat

end

end A015270.P3461550858497673025

/-! ## A015270.P15003741886668691951

`A380524(A372239(ceil(n/12)))`
-/

namespace A015270.P15003741886668691951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380524 (A372239 ⌈(n : ℚ) / 12⌉.toNat).toNat

end

end A015270.P15003741886668691951

/-!
# A015271: Gaussian binomial coefficient [ n,3 ] for q = -4.

The programs for A015271, there is no canonical definition to state claims against.
-/

/-! ## A015271.P14306219082715271192

`A015112(eq[1, col(n)-2])`
-/

namespace A015271.P14306219082715271192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015112 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A015271.P14306219082715271192

/-!
# A015272: Gaussian binomial coefficient [ n,3 ] for q = -5.

The programs for A015272, there is no canonical definition to state claims against.
-/

/-! ## A015272.P3140423106748364218

`A015113(∑[n+3]+6)`
-/

namespace A015272.P3140423106748364218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015113 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A015272.P3140423106748364218

/-!
# A015273: Gaussian binomial coefficient [ n,3 ] for q=-6.

The programs for A015273, there is no canonical definition to state claims against.
-/

/-! ## A015273.P9186267331908383851

`A015116(∑[n+3]+6)`
-/

namespace A015273.P9186267331908383851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015116 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A015273.P9186267331908383851

/-!
# A015274: Inverse of 1265th cyclotomic polynomial.

The programs for A015274, there is no canonical definition to state claims against.
-/

/-! ## A015274.P15308454383388148636

`A016339(A007091(n+4)+1)`
-/

namespace A015274.P15308454383388148636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 (A007091 (n + 4) + 1).toNat

end

end A015274.P15308454383388148636

/-! ## A015274.P8374160668788459711

`A016339(A024660(n))`
-/

namespace A015274.P8374160668788459711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 (A024660 n).toNat

end

end A015274.P8374160668788459711

/-!
# A015275: Gaussian binomial coefficient [ n,3 ] for q = -7.

The programs for A015275, there is no canonical definition to state claims against.
-/

/-! ## A015275.P9891556901012828734

`A015117(A167614(n+2))`
-/

namespace A015275.P9891556901012828734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015117 (A167614 (n + 2)).toNat

end

end A015275.P9891556901012828734

/-!
# A015276: Gaussian binomial coefficient [ n,3 ] for q = -8.

The programs for A015276, there is no canonical definition to state claims against.
-/

/-! ## A015276.P3250030484050801560

`A015118(∑[n+3]+6)`
-/

namespace A015276.P3250030484050801560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015118 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A015276.P3250030484050801560

/-!
# A015277: Gaussian binomial coefficient [ n,3 ] for q = -9.

The programs for A015277, there is no canonical definition to state claims against.
-/

/-! ## A015277.P15011886183905257543

`A015121(eq[3, col(n)])`
-/

namespace A015277.P15011886183905257543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015121 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A015277.P15011886183905257543

/-!
# A015278: Gaussian binomial coefficient [ n,3 ] for q = -10.

The programs for A015278, there is no canonical definition to state claims against.
-/

/-! ## A015278.P15894698761940960645

`A015123(∑[n+3]+6)`
-/

namespace A015278.P15894698761940960645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015123 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A015278.P15894698761940960645

/-!
# A015279: Gaussian binomial coefficient [ n,3 ] for q = -11.

The programs for A015279, there is no canonical definition to state claims against.
-/

/-! ## A015279.P4418007160434799457

`A015124(A167614(n+2))`
-/

namespace A015279.P4418007160434799457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015124 (A167614 (n + 2)).toNat

end

end A015279.P4418007160434799457

/-! ## A015279.P2893394420954479924

`A015124(∑[n+3]+n+3)`
-/

namespace A015279.P2893394420954479924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015124 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A015279.P2893394420954479924

/-!
# A015280: Inverse of 1271st cyclotomic polynomial.

The programs for A015280, there is no canonical definition to state claims against.
-/

/-! ## A015280.P4068911884743286263

`A015748(lt[A057079(n), A278984(n+5)])`
-/

namespace A015280.P4068911884743286263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278984 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015748 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015280.P4068911884743286263

/-! ## A015280.P13213372119845520306

`A015342((n+2)%A279135(n+2))`
-/

namespace A015280.P13213372119845520306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015342 (Int.tmod (n + 2 : ℤ) (A279135 (n + 2))).toNat

end

end A015280.P13213372119845520306

/-! ## A015280.P14301191089056669930

`A015748(A335467(n+1)+2)`
-/

namespace A015280.P14301191089056669930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015748 (A335467 (n + 1) + 2).toNat

end

end A015280.P14301191089056669930

/-! ## A015280.P12663839285411897802

`A015748(A333638(n+1)+1)`
-/

namespace A015280.P12663839285411897802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015748 (A333638 (n + 1) + 1).toNat

end

end A015280.P12663839285411897802

/-! ## A015280.P10174186014255968298

`A015970(A368100(n+1)-comp[A390676(n+1)])`
-/

namespace A015280.P10174186014255968298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390676 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A368100 (n + 1) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)).toNat

end

end A015280.P10174186014255968298

/-! ## A015280.P12062781332719622551

`A015256(A167025(n))`
-/

namespace A015280.P12062781332719622551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015256 (A167025 n).toNat

end

end A015280.P12062781332719622551

/-!
# A015281: Gaussian binomial coefficient [ n,3 ] for q = -12.

The programs for A015281, there is no canonical definition to state claims against.
-/

/-! ## A015281.P16077577811217995289

`A015125(∑[n+3]+6)`
-/

namespace A015281.P16077577811217995289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015125 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A015281.P16077577811217995289

/-!
# A015282: Inverse of 1273rd cyclotomic polynomial.

The programs for A015282, there is no canonical definition to state claims against.
-/

/-! ## A015282.P13274781536180795735

`A015358(lt[A015318(2*(n+2)), A027467(n+1)])`
-/

namespace A015282.P13274781536180795735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015318 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027467 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015358 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015282.P13274781536180795735

/-! ## A015282.P153523651159958353

`A015918(lt[A055290(n+2), A049410(n+1)])`
-/

namespace A015282.P153523651159958353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055290 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015918 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015282.P153523651159958353

/-! ## A015282.P5270925367482599867

`A015396(lt[A160256(3*n+1), A345576(n+1)])`
-/

namespace A015282.P5270925367482599867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160256 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345576 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015396 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A015282.P5270925367482599867

/-! ## A015282.P13805360259470049076

`A014542(∑[A350942(1+n)]+1)`
-/

namespace A015282.P13805360259470049076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350942 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014542 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A015282.P13805360259470049076

/-! ## A015282.P11829635554404708312

`2-row(A156079(A157684(n+1)))`
-/

namespace A015282.P11829635554404708312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (SequenceMachineLib.triRow (A156079 (A157684 (n + 1)).toNat).toNat : ℤ)

end

end A015282.P11829635554404708312

/-! ## A015282.P16460893901465958521

`A015852(record[A137579(n)+n])`
-/

namespace A015282.P16460893901465958521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015852 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A015282.P16460893901465958521

/-! ## A015282.P3097271224783079538

`1-∑[char[xor(5, A390001(2*(n+2)))]]`
-/

namespace A015282.P3097271224783079538
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A390001 (2 * (n + 2)))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A015282.P3097271224783079538

/-! ## A015282.P8124338148083191841

`round(21/(21+A327534(n+1)))`
-/

namespace A015282.P8124338148083191841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (21 / (21 + A327534 (n + 1) : ℚ))

end

end A015282.P8124338148083191841

/-! ## A015282.P904542837027662848

`round(root(round(12/(A359908(n+1)+1)), 7))`
-/

namespace A015282.P904542837027662848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway (12 / (A359908 (n + 1) + 1 : ℚ)) : ℝ) ^ (1 / (7 : ℝ)))

end

end A015282.P904542837027662848

/-! ## A015282.P11881562210321692681

`T(1, A316495(n+1)-(n+1))` with `a(0)=1, a(1)=1`
-/

namespace A015282.P11881562210321692681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a 1 (A316495 (n + 1) - (n + 1 : ℤ))

end

end A015282.P11881562210321692681

/-!
# A015283: Inverse of 1274th cyclotomic polynomial.

The programs for A015283, there is no canonical definition to state claims against.
-/

/-! ## A015283.P17889582218938398796

`A014023(n)*A014646(n)`
-/

namespace A015283.P17889582218938398796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014023 n * A014646 n

end

end A015283.P17889582218938398796

/-! ## A015283.P13612457745269754735

`A014646(n)*A033999(n)`
-/

namespace A015283.P13612457745269754735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014646 n * A033999 n

end

end A015283.P13612457745269754735

/-! ## A015283.P15039217455539526366

`A014646(n)*A081729(n)`
-/

namespace A015283.P15039217455539526366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014646 n * A081729 n

end

end A015283.P15039217455539526366

/-! ## A015283.P15908422508619534041

`A014646(n)*A099860(n)`
-/

namespace A015283.P15908422508619534041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014646 n * A099860 n

end

end A015283.P15908422508619534041

/-! ## A015283.P1941160089262546834

`A014646(n)*A016402(n)`
-/

namespace A015283.P1941160089262546834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014646 n * A016402 n

end

end A015283.P1941160089262546834

/-!
# A015284: Inverse of 1275th cyclotomic polynomial.

The programs for A015284, there is no canonical definition to state claims against.
-/

/-! ## A015284.P6114249523842263912

`A014264(A002266(n))*A079998(n)`
-/

namespace A015284.P6114249523842263912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014264 (A002266 n).toNat * A079998 n

end

end A015284.P6114249523842263912

/-! ## A015284.P4895619950998476297

`A014019(A004723(n)+A187224(n+1)*n)*A014984(n)`
-/

namespace A015284.P4895619950998476297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014019 (A004723 n + A187224 (n + 1) * (n : ℤ)).toNat * A014984 n

end

end A015284.P4895619950998476297

/-! ## A015284.P15200526389577119860

`A014812(A181654(n))*A014834(n)`
-/

namespace A015284.P15200526389577119860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014812 (A181654 n).toNat * A014834 n

end

end A015284.P15200526389577119860

/-!
# A015285: Inverse of 1276th cyclotomic polynomial.

The programs for A015285, there is no canonical definition to state claims against.
-/

/-! ## A015285.P70433917649872073

`xor(A015366(A380929(n+4)-2), A015373(n))`
-/

namespace A015285.P70433917649872073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A015366 (A380929 (n + 4) - 2).toNat) (A015373 n)

end

end A015285.P70433917649872073

/-! ## A015285.P2424817764755321781

`A015901(n)-A015901(A135850(n+1))`
-/

namespace A015285.P2424817764755321781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015901 n - A015901 (A135850 (n + 1)).toNat

end

end A015285.P2424817764755321781

/-! ## A015285.P3111589503889066668

`A015813(n)-A015802(A015799(n+3))`
-/

namespace A015285.P3111589503889066668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015813 n - A015802 (A015799 (n + 3)).toNat

end

end A015285.P3111589503889066668

/-!
# A015286: Gaussian binomial coefficient [ n,3 ] for q = -13.

The programs for A015286, there is no canonical definition to state claims against.
-/

/-! ## A015286.P12750690245403889973

`A015129(∑[n+3]+6)`
-/

namespace A015286.P12750690245403889973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015129 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A015286.P12750690245403889973

/-!
# A015287: Gaussian binomial coefficient [ n,4 ] for q = -2.

The programs for A015287, there is no canonical definition to state claims against.
-/

/-! ## A015287.P37780197946304363

`∑[A334908(n)]`
-/

namespace A015287.P37780197946304363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015287.P37780197946304363

/-! ## A015287.P14277576814585675584

`∑[A015266(n+3)*A122803(n)]`
-/

namespace A015287.P14277576814585675584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015266 (n + 3) * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015287.P14277576814585675584

/-! ## A015287.P8970446553482817127

`∑[∑[A015249(n+2)*A083424(n)]]`
-/

namespace A015287.P8970446553482817127
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015249 (n + 2) * A083424 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015287.P8970446553482817127

/-! ## A015287.P8489140119702894547

`A015109(eq[4, A002262(n)])`
-/

namespace A015287.P8489140119702894547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015109 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A015287.P8489140119702894547

/-!
# A015288: Gaussian binomial coefficient [ n,4 ] for q = -3.

The programs for A015288, there is no canonical definition to state claims against.
-/

/-! ## A015288.P5073088146812838942

`A015110(A000217(n+4)+4)`
-/

namespace A015288.P5073088146812838942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015110 (A000217 (n + 4) + 4).toNat

end

end A015288.P5073088146812838942

/-! ## A015288.P17347821281645710402

`A015110(A052905(n+2))`
-/

namespace A015288.P17347821281645710402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015110 (A052905 (n + 2)).toNat

end

end A015288.P17347821281645710402

/-!
# A015289: Gaussian binomial coefficient [ n,4 ] for q = -4.

The programs for A015289, there is no canonical definition to state claims against.
-/

/-! ## A015289.P7317472584230197658

`A015112(eq[2, col(n)-2])`
-/

namespace A015289.P7317472584230197658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015112 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A015289.P7317472584230197658

/-!
# A015290: Inverse of 1281st cyclotomic polynomial.

The programs for A015290, there is no canonical definition to state claims against.
-/

/-! ## A015290.P1106857138677489260

`A016310(A342791(2+n))`
-/

namespace A015290.P1106857138677489260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016310 (A342791 (2 + n)).toNat

end

end A015290.P1106857138677489260

/-! ## A015290.P782924905233789935

`A015228(A017882(n))*A015248(n)`
-/

namespace A015290.P782924905233789935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015228 (A017882 n).toNat * A015248 n

end

end A015290.P782924905233789935

/-!
# A015291: Gaussian binomial coefficient [ n,4 ] for q = -5.

The programs for A015291, there is no canonical definition to state claims against.
-/

/-! ## A015291.P17705670475913103058

`A015113(eq[2, col(n)-2])`
-/

namespace A015291.P17705670475913103058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015113 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A015291.P17705670475913103058

/-!
# A015292: Gaussian binomial coefficient [ n,4 ] for q = -6.

The programs for A015292, there is no canonical definition to state claims against.
-/

/-! ## A015292.P7963936302982453277

`A015116(eq[4, A002262(n)])`
-/

namespace A015292.P7963936302982453277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015116 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A015292.P7963936302982453277

/-! ## A015292.P5085086692342063322

`A015116(∑[n+5]+5)`
-/

namespace A015292.P5085086692342063322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015116 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A015292.P5085086692342063322

/-!
# A015293: Gaussian binomial coefficient [ n,4 ] for q = -7.

The programs for A015293, there is no canonical definition to state claims against.
-/

/-! ## A015293.P4260283321149962755

`A015117(eq[4, col(n)])`
-/

namespace A015293.P4260283321149962755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015117 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A015293.P4260283321149962755

/-!
# A015294: Gaussian binomial coefficient [ n,4 ] for q = -8.

The programs for A015294, there is no canonical definition to state claims against.
-/

/-! ## A015294.P8173612330665921734

`A015118(∑[n+5]+5)`
-/

namespace A015294.P8173612330665921734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015118 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A015294.P8173612330665921734

/-!
# A015295: Gaussian binomial coefficient [ n,4 ] for q = -9.

The programs for A015295, there is no canonical definition to state claims against.
-/

/-! ## A015295.P9043571594285276005

`A015121(eq[2, col(n)-2])`
-/

namespace A015295.P9043571594285276005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015121 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A015295.P9043571594285276005

/-!
# A015296: Inverse of 1287th cyclotomic polynomial.

The programs for A015296, there is no canonical definition to state claims against.
-/

/-! ## A015296.P16423338503408533449

`A016266(A107830(C(2, n)+n))*A016286(n)`
-/

namespace A015296.P16423338503408533449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016266 (A107830 (Nat.choose 2 n + n)).toNat * A016286 n

end

end A015296.P16423338503408533449

/-! ## A015296.P3552835952736400262

`A016266(A107830(n+2))*A016286(n)`
-/

namespace A015296.P3552835952736400262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016266 (A107830 (n + 2)).toNat * A016286 n

end

end A015296.P3552835952736400262

/-! ## A015296.P11699828950738576111

`A016350(comp[A325656(2*n+1)-1]-1)*A016354(n)`
-/

namespace A015296.P11699828950738576111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325656 (2 * n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016350 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n - 1) * A016354 n

end

end A015296.P11699828950738576111

/-! ## A015296.P10188772742403807754

`A016266(comp[A337239(T(n-1,k)+2*T(n-2,k-1)+n)])*A016286(n)` with `a(0)=2`
-/

namespace A015296.P10188772742403807754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A337239 (SequenceMachineLib.triUp f1 n + 2 * SequenceMachineLib.triUp2Left f1 n + (n : ℤ)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016266 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) * A016286 n

end

end A015296.P10188772742403807754

/-! ## A015296.P15153840484239447474

`A016286(n)*A316827(A333351(n))`
-/

namespace A015296.P15153840484239447474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016286 n * A316827 (A333351 n).toNat

end

end A015296.P15153840484239447474

/-!
# A015297: Inverse of 1288th cyclotomic polynomial.

The programs for A015297, there is no canonical definition to state claims against.
-/

/-! ## A015297.P10009828557264997348

`A014653(gcd(n, ∑[n]))`
-/

namespace A015297.P10009828557264997348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014653 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A015297.P10009828557264997348

/-! ## A015297.P10637205749474823600

`A014017(A067043(n))`
-/

namespace A015297.P10637205749474823600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 (A067043 n).toNat

end

end A015297.P10637205749474823600

/-! ## A015297.P465286403333761705

`A016033(n)%A364855(n)`
-/

namespace A015297.P465286403333761705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016033 n) (A364855 n)

end

end A015297.P465286403333761705

/-! ## A015297.P11729305163559430185

`A015517(n)*A015681(record[A304529(n+1)])`
-/

namespace A015297.P11729305163559430185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304529 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015517 n * A015681 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A015297.P11729305163559430185

/-! ## A015297.P13741633225882249925

`A015681(record[A304529(n+1)])*A016192(n)`
-/

namespace A015297.P13741633225882249925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304529 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015681 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat * A016192 n

end

end A015297.P13741633225882249925

/-! ## A015297.P9361489210707489000

`A015681(record[A304529(n+2)]-A016192(n))`
-/

namespace A015297.P9361489210707489000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304529 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015681 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A016192 n).toNat

end

end A015297.P9361489210707489000

/-!
# A015298: Gaussian binomial coefficient [ n,4 ] for q = -10.

The programs for A015298, there is no canonical definition to state claims against.
-/

/-! ## A015298.P16503870226016095663

`A015123(A056000(n)+14)`
-/

namespace A015298.P16503870226016095663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015123 (A056000 n + 14).toNat

end

end A015298.P16503870226016095663

/-!
# A015299: Inverse of 1290th cyclotomic polynomial.

The programs for A015299, there is no canonical definition to state claims against.
-/

/-! ## A015299.P14260127293636729090

`A014654(n)*A033999(n)`
-/

namespace A015299.P14260127293636729090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014654 n * A033999 n

end

end A015299.P14260127293636729090

/-! ## A015299.P17160937513338396971

`A015419(A175427(n+1))`
-/

namespace A015299.P17160937513338396971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015419 (A175427 (n + 1)).toNat

end

end A015299.P17160937513338396971

