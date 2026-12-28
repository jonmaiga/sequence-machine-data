import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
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
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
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
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
import Seq.B009.C000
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.window7_closers_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A325001: Array read by descending antidiagonals: A(n,k) is the number of achiral colorings of the facets (or vertices) of a regular n-dimensional simplex using up to k colors.

The programs for A325001, the canonical program `A325001.P17073485718040641649` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325001 has offset 1).

The definition of A325001 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325001.P17073485718040641649

`T(n-1,k)+C(row(n), col(n))+T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A325001

/-- `T(n-1,k)+C(row(n), col(n))+T(n-2,k-1)` -/
def P17073485718040641649.Spec : Prop :=
  ∀ n, (P17073485718040641649.a n : ℤ) = A325001 (n + 1)

theorem P17073485718040641649.correct : P17073485718040641649.Spec := by
  intro n
  simp only [A325001, Nat.add_sub_cancel]

end A325001

/-! ## A325001.P10685400167721340329

`C(row(n)-col(n), col(n))+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A325001.P10685400167721340329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat (SequenceMachineLib.triCol n) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A325001.P10685400167721340329

namespace A325001

/-- `C(row(n)-col(n), col(n))+T(n-1,k)+T(n-1,k-1)` -/
def P10685400167721340329.Spec : Prop :=
  ∀ n, (P10685400167721340329.a n : ℤ) = A325001 (n + 1)

end A325001

/-! ## A325001.P6624385885810089640

`T(n-1,k)+A052553(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A325001.P6624385885810089640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A052553 n + SequenceMachineLib.triUpLeft a n)

end

end A325001.P6624385885810089640

namespace A325001

/-- `T(n-1,k)+A052553(n)+T(n-1,k-1)` -/
def P6624385885810089640.Spec : Prop :=
  ∀ n, P6624385885810089640.a n = A325001 (n + 1)

end A325001

/-! ## A325001.P7647665406360302094

`A007318(n)+T(n-1,k)+T(n-2,k-1)` with `a(0)=1`
-/

namespace A325001.P7647665406360302094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2Left a n

end

end A325001.P7647665406360302094

namespace A325001

/-- `A007318(n)+T(n-1,k)+T(n-2,k-1)` -/
def P7647665406360302094.Spec : Prop :=
  ∀ n, P7647665406360302094.a n = A325001 (n + 1)

end A325001

/-! ## A325001.P10067469493069616542

`Δ[A102363(n)]+T(n-2,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A325001.P10067469493069616542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp a n)

end

end A325001.P10067469493069616542

namespace A325001

/-- `Δ[A102363(n)]+T(n-2,k-1)+T(n-1,k)` -/
def P10067469493069616542.Spec : Prop :=
  ∀ n, P10067469493069616542.a n = A325001 (n + 1)

end A325001

/-! ## A325001.P4756022877774939287

`abs(A130595(n))+T(n-1,k)-(T(n-2,k-1)-2*T(n-2,k-1))` with `a(0)=1`
-/

namespace A325001.P4756022877774939287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A130595 n| + (SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n - 2 * SequenceMachineLib.triUp2Left a n))

end

end A325001.P4756022877774939287

namespace A325001

/-- `abs(A130595(n))+T(n-1,k)-(T(n-2,k-1)-2*T(n-2,k-1))` -/
def P4756022877774939287.Spec : Prop :=
  ∀ n, P4756022877774939287.a n = A325001 (n + 1)

end A325001

/-! ## A325001.P16036116258780999320

`T(n-1,k)-(T(n-2,k-1)-2*T(n-2,k-1))+A014473(n)+1` with `a(0)=1`
-/

namespace A325001.P16036116258780999320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n - 2 * SequenceMachineLib.triUp2Left a n) + (A014473 n + 1)

end

end A325001.P16036116258780999320

namespace A325001

/-- `T(n-1,k)-(T(n-2,k-1)-2*T(n-2,k-1))+A014473(n)+1` -/
def P16036116258780999320.Spec : Prop :=
  ∀ n, P16036116258780999320.a n = A325001 (n + 1)

end A325001

/-! ## A325001.P16442099754098986216

`A005843(A104712(n+2))-A324999(n+1)`
-/

namespace A325001.P16442099754098986216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A104712 (n + 2)).toNat - A324999 (n + 1)

end

end A325001.P16442099754098986216

namespace A325001

/-- `A005843(A104712(n+2))-A324999(n+1)` -/
def P16442099754098986216.Spec : Prop :=
  ∀ n, P16442099754098986216.a n = A325001 (n + 1)

end A325001

/-!
# A325002: Triangle read by rows: T(n,k) is the number of oriented colorings of the facets (or vertices) of a regular n-dimensional simplex using exactly k colors.

The programs for A325002, the canonical program `A325002.P12992565631191484110` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325002 has offset 1).

The definition of A325002 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325002.P9205207564657073701

`char[∑[n]-2]+A007318(n+1)`
-/

namespace A325002.P9205207564657073701
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + A007318 (n + 1)

end

end A325002.P9205207564657073701

namespace A325002

/-- `char[∑[n]-2]+A007318(n+1)` -/
def P9205207564657073701.Spec : Prop :=
  ∀ n, P9205207564657073701.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P13851598648923096542

`A133138(n)-A156644(n)`
-/

namespace A325002.P13851598648923096542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133138 n - A156644 n

end

end A325002.P13851598648923096542

namespace A325002

/-- `A133138(n)-A156644(n)` -/
def P13851598648923096542.Spec : Prop :=
  ∀ n, P13851598648923096542.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P5195282824856468236

`gcd(A251635(n), A325003(n+1))`
-/

namespace A325002.P5195282824856468236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A251635 n) (A325003 (n + 1))

end

end A325002.P5195282824856468236

namespace A325002

/-- `gcd(A251635(n), A325003(n+1))` -/
def P5195282824856468236.Spec : Prop :=
  ∀ n, (P5195282824856468236.a n : ℤ) = A325002 (n + 1)

end A325002

/-! ## A325002.P3743042013888513467

`A007318(n+1)+A073423(n+2)`
-/

namespace A325002.P3743042013888513467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) + A073423 (n + 2)

end

end A325002.P3743042013888513467

namespace A325002

/-- `A007318(n+1)+A073423(n+2)` -/
def P3743042013888513467.Spec : Prop :=
  ∀ n, P3743042013888513467.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P11895287528004087367

`max(A007318(n+1), A167194(n+1))`
-/

namespace A325002.P11895287528004087367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A007318 (n + 1)) (A167194 (n + 1))

end

end A325002.P11895287528004087367

namespace A325002

/-- `max(A007318(n+1), A167194(n+1))` -/
def P11895287528004087367.Spec : Prop :=
  ∀ n, P11895287528004087367.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P10007976704137850077

`A023531(n+1)+Δ[A102363(n+1)]`
-/

namespace A325002.P10007976704137850077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (n + 1) + (f1 (n + 1) - f1 n)

end

end A325002.P10007976704137850077

namespace A325002

/-- `A023531(n+1)+Δ[A102363(n+1)]` -/
def P10007976704137850077.Spec : Prop :=
  ∀ n, P10007976704137850077.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P4241719031279669660

`A132440(n)+A007318(n+1)-A218234(n)`
-/

namespace A325002.P4241719031279669660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132440 n + A007318 (n + 1) - A218234 n

end

end A325002.P4241719031279669660

namespace A325002

/-- `A132440(n)+A007318(n+1)-A218234(n)` -/
def P4241719031279669660.Spec : Prop :=
  ∀ n, P4241719031279669660.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P6579689648028027988

`A007318(n+1)+A132440(n)/A007318(n)`
-/

namespace A325002.P6579689648028027988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 (n + 1) : ℚ) + (A132440 n : ℚ) / (A007318 n : ℚ)

end

end A325002.P6579689648028027988

namespace A325002

/-- `A007318(n+1)+A132440(n)/A007318(n)` -/
def P6579689648028027988.Spec : Prop :=
  ∀ n, P6579689648028027988.a n = (A325002 (n + 1) : ℚ)

end A325002

/-! ## A325002.P11019148697006804389

`A007318(n+1)+A007318(n+1)-A325003(n+1)`
-/

namespace A325002.P11019148697006804389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) + A007318 (n + 1) - A325003 (n + 1)

end

end A325002.P11019148697006804389

namespace A325002

/-- `A007318(n+1)+A007318(n+1)-A325003(n+1)` -/
def P11019148697006804389.Spec : Prop :=
  ∀ n, P11019148697006804389.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P16805317124808938721

`A132044(n+1)+A023532(n)`
-/

namespace A325002.P16805317124808938721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132044 (n + 1) + A023532 n

end

end A325002.P16805317124808938721

namespace A325002

/-- `A132044(n+1)+A023532(n)` -/
def P16805317124808938721.Spec : Prop :=
  ∀ n, P16805317124808938721.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P6376349518053148785

`A206735(n+1)+A103451(n+1)`
-/

namespace A325002.P6376349518053148785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 (n + 1) + A103451 (n + 1)

end

end A325002.P6376349518053148785

namespace A325002

/-- `A206735(n+1)+A103451(n+1)` -/
def P6376349518053148785.Spec : Prop :=
  ∀ n, P6376349518053148785.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P7011469443429656688

`A134059(n+1)-A129994(n+1)`
-/

namespace A325002.P7011469443429656688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134059 (n + 1) - A129994 (n + 1)

end

end A325002.P7011469443429656688

namespace A325002

/-- `A134059(n+1)-A129994(n+1)` -/
def P7011469443429656688.Spec : Prop :=
  ∀ n, P7011469443429656688.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P12992565631191484110

`A206735(n+1)+A103452(n+1)²`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A325002

/-- `A206735(n+1)+A103452(n+1)²` -/
def P12992565631191484110.Spec : Prop :=
  ∀ n, P12992565631191484110.a n = A325002 (n + 1)

theorem P12992565631191484110.correct : P12992565631191484110.Spec := by
  intro n
  simp only [A325002, Nat.add_sub_cancel]

end A325002

/-! ## A325002.P10326124400922681033

`A007318(n+1)+Δ[A003056(n+1)]`
-/

namespace A325002.P10326124400922681033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) + (f1 (n + 1) - f1 n)

end

end A325002.P10326124400922681033

namespace A325002

/-- `A007318(n+1)+Δ[A003056(n+1)]` -/
def P10326124400922681033.Spec : Prop :=
  ∀ n, P10326124400922681033.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P5531317500961191720

`Δ[A102363(n+1)+A003056(n+1)]`
-/

namespace A325002.P5531317500961191720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (n + 1) + A003056 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A325002.P5531317500961191720

namespace A325002

/-- `Δ[A102363(n+1)+A003056(n+1)]` -/
def P5531317500961191720.Spec : Prop :=
  ∀ n, P5531317500961191720.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P1738743856513504958

`A007318(n+1)+A097806(n)*A133566(n+2)`
-/

namespace A325002.P1738743856513504958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) + A097806 n * A133566 (n + 2)

end

end A325002.P1738743856513504958

namespace A325002

/-- `A007318(n+1)+A097806(n)*A133566(n+2)` -/
def P1738743856513504958.Spec : Prop :=
  ∀ n, P1738743856513504958.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P17270596686011367322

`A007318(n+1)+A026729(n+1)*A164925(n+1)`
-/

namespace A325002.P17270596686011367322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) + A026729 (n + 1) * A164925 (n + 1)

end

end A325002.P17270596686011367322

namespace A325002

/-- `A007318(n+1)+A026729(n+1)*A164925(n+1)` -/
def P17270596686011367322.Spec : Prop :=
  ∀ n, P17270596686011367322.a n = A325002 (n + 1)

end A325002

/-! ## A325002.P15907388225445432893

`A007318(n+1)+A130123(n+1)/A013609(n+1)`
-/

namespace A325002.P15907388225445432893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 (n + 1) : ℚ) + (A130123 (n + 1) : ℚ) / (A013609 (n + 1) : ℚ)

end

end A325002.P15907388225445432893

namespace A325002

/-- `A007318(n+1)+A130123(n+1)/A013609(n+1)` -/
def P15907388225445432893.Spec : Prop :=
  ∀ n, P15907388225445432893.a n = (A325002 (n + 1) : ℚ)

end A325002

/-! ## A325002.P14695219962628573221

`A007318(n+1)+A136521(n+1)/A028326(n+1)`
-/

namespace A325002.P14695219962628573221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 (n + 1) : ℚ) + (A136521 (n + 1) : ℚ) / (A028326 (n + 1) : ℚ)

end

end A325002.P14695219962628573221

namespace A325002

/-- `A007318(n+1)+A136521(n+1)/A028326(n+1)` -/
def P14695219962628573221.Spec : Prop :=
  ∀ n, P14695219962628573221.a n = (A325002 (n + 1) : ℚ)

end A325002

/-! ## A325002.P11035268378883552606

`A007318(n+1)+A115359(n+1)*A129565(n+2)`
-/

namespace A325002.P11035268378883552606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) + A115359 (n + 1) * A129565 (n + 2)

end

end A325002.P11035268378883552606

namespace A325002

/-- `A007318(n+1)+A115359(n+1)*A129565(n+2)` -/
def P11035268378883552606.Spec : Prop :=
  ∀ n, P11035268378883552606.a n = A325002 (n + 1)

end A325002

/-!
# A325003: Triangle read by rows: T(n,k) is the number of achiral colorings of the facets (or vertices) of a regular n-dimensional simplex using exactly k colors.

The programs for A325003, the canonical program `A325003.P3758241558245847903` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325003 has offset 1).

The definition of A325003 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325003.P3758241558245847903

`A198321(2+n)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A325003

/-- `A198321(2+n)` -/
def P3758241558245847903.Spec : Prop :=
  ∀ n, P3758241558245847903.a n = A325003 (n + 1)

theorem P3758241558245847903.correct : P3758241558245847903.Spec := by
  intro n
  simp only [A325003, Nat.add_sub_cancel]

end A325003

/-! ## A325003.P7012722693610542761

`floor(A131127(1+n)/2)`
-/

namespace A325003.P7012722693610542761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A131127 (1 + n) : ℚ) / 2⌋

end

end A325003.P7012722693610542761

namespace A325003

/-- `floor(A131127(1+n)/2)` -/
def P7012722693610542761.Spec : Prop :=
  ∀ n, P7012722693610542761.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P5442381985942645872

`A007318(n+1)-char[∑[n]-2]`
-/

namespace A325003.P5442381985942645872
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A325003.P5442381985942645872

namespace A325003

/-- `A007318(n+1)-char[∑[n]-2]` -/
def P5442381985942645872.Spec : Prop :=
  ∀ n, P5442381985942645872.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P11401282405048892632

`lcm(A117568(n), A325002(n+1))`
-/

namespace A325003.P11401282405048892632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A117568 n) (A325002 (n + 1))

end

end A325003.P11401282405048892632

namespace A325003

/-- `lcm(A117568(n), A325002(n+1))` -/
def P11401282405048892632.Spec : Prop :=
  ∀ n, (P11401282405048892632.a n : ℤ) = A325003 (n + 1)

end A325003

/-! ## A325003.P8630501018791758583

`A117568(n)²*A007318(n+1)`
-/

namespace A325003.P8630501018791758583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117568 n ^ 2 * A007318 (n + 1)

end

end A325003.P8630501018791758583

namespace A325003

/-- `A117568(n)²*A007318(n+1)` -/
def P8630501018791758583.Spec : Prop :=
  ∀ n, P8630501018791758583.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P18408953456446688787

`A104795(1+n)-1`
-/

namespace A325003.P18408953456446688787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104795 (1 + n) - 1

end

end A325003.P18408953456446688787

namespace A325003

/-- `A104795(1+n)-1` -/
def P18408953456446688787.Spec : Prop :=
  ∀ n, P18408953456446688787.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P7859220662207884356

`floor(A129994(1+n)/2)`
-/

namespace A325003.P7859220662207884356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A129994 (1 + n) : ℚ) / 2⌋

end

end A325003.P7859220662207884356

namespace A325003

/-- `floor(A129994(1+n)/2)` -/
def P7859220662207884356.Spec : Prop :=
  ∀ n, P7859220662207884356.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P10585618387969137352

`floor(A131111(n+1)/3)`
-/

namespace A325003.P10585618387969137352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A131111 (n + 1) : ℚ) / 3⌋

end

end A325003.P10585618387969137352

namespace A325003

/-- `floor(A131111(n+1)/3)` -/
def P10585618387969137352.Spec : Prop :=
  ∀ n, P10585618387969137352.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P5067268893304127150

`Δ[floor(∑[A131108(n)]/2)]`
-/

namespace A325003.P5067268893304127150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131108 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A325003.P5067268893304127150

namespace A325003

/-- `Δ[floor(∑[A131108(n)]/2)]` -/
def P5067268893304127150.Spec : Prop :=
  ∀ n, P5067268893304127150.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P13491974410142929744

`A193815(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A325003.P13491974410142929744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A193815 (n + 1) - a (n - 1)

end

end A325003.P13491974410142929744

namespace A325003

/-- `A193815(n+1)-a(n-1)` -/
def P13491974410142929744.Spec : Prop :=
  ∀ n, P13491974410142929744.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P1506145980651899613

`A132735(n+1)-A023532(n)`
-/

namespace A325003.P1506145980651899613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132735 (n + 1) - A023532 n

end

end A325003.P1506145980651899613

namespace A325003

/-- `A132735(n+1)-A023532(n)` -/
def P1506145980651899613.Spec : Prop :=
  ∀ n, P1506145980651899613.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P17107332374445833437

`A132749(n+1)-A097806(n)`
-/

namespace A325003.P17107332374445833437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 (n + 1) - A097806 n

end

end A325003.P17107332374445833437

namespace A325003

/-- `A132749(n+1)-A097806(n)` -/
def P17107332374445833437.Spec : Prop :=
  ∀ n, P17107332374445833437.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P8405596147632440062

`A206735(A103452(n+1)+n+1)`
-/

namespace A325003.P8405596147632440062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 (A103452 (n + 1) + (n + 1 : ℤ)).toNat

end

end A325003.P8405596147632440062

namespace A325003

/-- `A206735(A103452(n+1)+n+1)` -/
def P8405596147632440062.Spec : Prop :=
  ∀ n, P8405596147632440062.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P3871366040835063534

`A132071(n+1)-A002024(n+1)`
-/

namespace A325003.P3871366040835063534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132071 (n + 1) - A002024 (n + 1)

end

end A325003.P3871366040835063534

namespace A325003

/-- `A132071(n+1)-A002024(n+1)` -/
def P3871366040835063534.Spec : Prop :=
  ∀ n, P3871366040835063534.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P688673618996773726

`A129994(n+1)-A007318(n+1)`
-/

namespace A325003.P688673618996773726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129994 (n + 1) - A007318 (n + 1)

end

end A325003.P688673618996773726

namespace A325003

/-- `A129994(n+1)-A007318(n+1)` -/
def P688673618996773726.Spec : Prop :=
  ∀ n, P688673618996773726.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P4798643045922613957

`A132749(n+1)-A103451(n+1)`
-/

namespace A325003.P4798643045922613957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 (n + 1) - A103451 (n + 1)

end

end A325003.P4798643045922613957

namespace A325003

/-- `A132749(n+1)-A103451(n+1)` -/
def P4798643045922613957.Spec : Prop :=
  ∀ n, P4798643045922613957.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P7130059685499722701

`A131112(n+1)-A131111(n+1)`
-/

namespace A325003.P7130059685499722701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131112 (n + 1) - A131111 (n + 1)

end

end A325003.P7130059685499722701

namespace A325003

/-- `A131112(n+1)-A131111(n+1)` -/
def P7130059685499722701.Spec : Prop :=
  ∀ n, P7130059685499722701.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P7879032962310964240

`A131113(n+1)-A131112(n+1)`
-/

namespace A325003.P7879032962310964240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131113 (n + 1) - A131112 (n + 1)

end

end A325003.P7879032962310964240

namespace A325003

/-- `A131113(n+1)-A131112(n+1)` -/
def P7879032962310964240.Spec : Prop :=
  ∀ n, P7879032962310964240.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P4952403038195416526

`A131114(n+1)-A131113(n+1)`
-/

namespace A325003.P4952403038195416526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131114 (n + 1) - A131113 (n + 1)

end

end A325003.P4952403038195416526

namespace A325003

/-- `A131114(n+1)-A131113(n+1)` -/
def P4952403038195416526.Spec : Prop :=
  ∀ n, P4952403038195416526.a n = A325003 (n + 1)

end A325003

/-! ## A325003.P9175161608288157501

`A131115(n+1)-A131114(n+1)`
-/

namespace A325003.P9175161608288157501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131115 (n + 1) - A131114 (n + 1)

end

end A325003.P9175161608288157501

namespace A325003

/-- `A131115(n+1)-A131114(n+1)` -/
def P9175161608288157501.Spec : Prop :=
  ∀ n, P9175161608288157501.a n = A325003 (n + 1)

end A325003

/-!
# A325004: Array read by descending antidiagonals: A(n,k) is the number of oriented colorings of the facets of a regular n-dimensional orthotope using up to k colors.

The programs for A325004, there is no canonical definition to state claims against.
-/

/-! ## A325004.P17989466763229170403

`A325006(1+n)+A325005(n+1)`
-/

namespace A325004.P17989466763229170403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325006 (1 + n) + A325005 (n + 1)

end

end A325004.P17989466763229170403

/-! ## A325004.P5527894122108940299

`A325007(n+1)+2*A325006(n+1)`
-/

namespace A325004.P5527894122108940299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325007 (n + 1) + 2 * A325006 (n + 1)

end

end A325004.P5527894122108940299

/-! ## A325004.P5969417070625683986

`2*A325005(n+1)-A325007(n+1)`
-/

namespace A325004.P5969417070625683986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325005 (n + 1) - A325007 (n + 1)

end

end A325004.P5969417070625683986

/-! ## A325004.P14878560307000842946

`A325006(n+1)+A098568(A099375(n)+n)`
-/

namespace A325004.P14878560307000842946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325006 (n + 1) + A098568 (A099375 n + (n : ℤ)).toNat

end

end A325004.P14878560307000842946

/-! ## A325004.P11614386609416516749

`A325006(n+1)+A098568(A038722(n+1)+A003056(n))`
-/

namespace A325004.P11614386609416516749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325006 (n + 1) + A098568 (A038722 (n + 1) + A003056 n).toNat

end

end A325004.P11614386609416516749

/-! ## A325004.P2828340625634695239

`A325007(n+1)+A005843(A325006(n+1))`
-/

namespace A325004.P2828340625634695239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325007 (n + 1) + A005843 (A325006 (n + 1)).toNat

end

end A325004.P2828340625634695239

/-!
# A325005: Array read by descending antidiagonals: A(n,k) is the number of unoriented colorings of the facets of a regular n-dimensional orthotope using up to k colors.

The programs for A325005, there is no canonical definition to state claims against.
-/

/-! ## A325005.P15458211467239366971

`A325007(1+n)+A325006(n+1)`
-/

namespace A325005.P15458211467239366971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325007 (1 + n) + A325006 (n + 1)

end

end A325005.P15458211467239366971

/-! ## A325005.P17421793459062543238

`A325004(1+n)-A325006(n+1)`
-/

namespace A325005.P17421793459062543238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325004 (1 + n) - A325006 (n + 1)

end

end A325005.P17421793459062543238

/-! ## A325005.P9884447451682102232

`(A325007(n+1)+A325004(n+1))/2`
-/

namespace A325005.P9884447451682102232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325007 (n + 1) + A325004 (n + 1) : ℚ) / 2

end

end A325005.P9884447451682102232

/-! ## A325005.P561351407942519342

`A098568(A099375(n)+n)`
-/

namespace A325005.P561351407942519342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098568 (A099375 n + (n : ℤ)).toNat

end

end A325005.P561351407942519342

/-! ## A325005.P14269095747271443145

`A098568(A380649(n+1))`
-/

namespace A325005.P14269095747271443145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098568 (A380649 (n + 1)).toNat

end

end A325005.P14269095747271443145

/-!
# A325006: Array read by descending antidiagonals: A(n,k) is the number of chiral pairs of colorings of the facets of a regular n-dimensional orthotope using up to k colors.

The programs for A325006, the canonical program `A325006.P14109210550135357079` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325006 has offset 1).

The definition of A325006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A325006.P14109210550135357079

`C(C(row(n)-col(n)+1, 2), col(n)+1)`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A325006

/-- `C(C(row(n)-col(n)+1, 2), col(n)+1)` -/
def P14109210550135357079.Spec : Prop :=
  ∀ n, (P14109210550135357079.a n : ℤ) = A325006 (n + 1)

theorem P14109210550135357079.correct : P14109210550135357079.Spec := by
  intro n
  simp only [A325006, Nat.add_sub_cancel]

end A325006

/-! ## A325006.P18399809256155957684

`C(C(A004736(n+1), 2), col(n)+1)`
-/

namespace A325006.P18399809256155957684
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (A004736 (n + 1)).toNat 2) (SequenceMachineLib.triCol n + 1)

end

end A325006.P18399809256155957684

namespace A325006

/-- `C(C(A004736(n+1), 2), col(n)+1)` -/
def P18399809256155957684.Spec : Prop :=
  ∀ n, (P18399809256155957684.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P11148886445634445452

`C(A000217(A025581(n)), col(n)+1)`
-/

namespace A325006.P11148886445634445452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000217 (A025581 n).toNat).toNat (SequenceMachineLib.triCol n + 1)

end

end A325006.P11148886445634445452

namespace A325006

/-- `C(A000217(A025581(n)), col(n)+1)` -/
def P11148886445634445452.Spec : Prop :=
  ∀ n, (P11148886445634445452.a n : ℤ) = A325006 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11148886445634445452.correct : P11148886445634445452.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A325006] [A325006.P11148886445634445452.a, A325006.P14109210550135357079.a] [A000217, A000217.P10269402890581615239.a, A025581, A025581.P16112744757063613497.a]

end A325006

/-! ## A325006.P11097347585470060049

`C(C(A004736(n+1), 2), A002260(n+1))`
-/

namespace A325006.P11097347585470060049
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (A004736 (n + 1)).toNat 2) (A002260 (n + 1)).toNat

end

end A325006.P11097347585470060049

namespace A325006

/-- `C(C(A004736(n+1), 2), A002260(n+1))` -/
def P11097347585470060049.Spec : Prop :=
  ∀ n, (P11097347585470060049.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P16218341838850739799

`C(C(A004736(n+1), 2), A285730(n+1))`
-/

namespace A325006.P16218341838850739799
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (A004736 (n + 1)).toNat 2) (A285730 (n + 1)).toNat

end

end A325006.P16218341838850739799

namespace A325006

/-- `C(C(A004736(n+1), 2), A285730(n+1))` -/
def P16218341838850739799.Spec : Prop :=
  ∀ n, (P16218341838850739799.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P10686147192941258703

`C(A000217(A025581(n)), A002260(n+1))`
-/

namespace A325006.P10686147192941258703
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000217 (A025581 n).toNat).toNat (A002260 (n + 1)).toNat

end

end A325006.P10686147192941258703

namespace A325006

/-- `C(A000217(A025581(n)), A002260(n+1))` -/
def P10686147192941258703.Spec : Prop :=
  ∀ n, (P10686147192941258703.a n : ℤ) = A325006 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10686147192941258703.correct : P10686147192941258703.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A325006] [A325006.P10686147192941258703.a, A325006.P14109210550135357079.a] [A000217, A000217.P10269402890581615239.a, A002260, A002260.P9170571874073898642.a, A025581, A025581.P16112744757063613497.a]

end A325006

/-! ## A325006.P12405103461760507201

`C(A000217(A025581(n)), A002262(n)+1)`
-/

namespace A325006.P12405103461760507201
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000217 (A025581 n).toNat).toNat (A002262 n + 1).toNat

end

end A325006.P12405103461760507201

namespace A325006

/-- `C(A000217(A025581(n)), A002262(n)+1)` -/
def P12405103461760507201.Spec : Prop :=
  ∀ n, (P12405103461760507201.a n : ℤ) = A325006 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12405103461760507201.correct : P12405103461760507201.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A325006] [A325006.P12405103461760507201.a, A325006.P14109210550135357079.a] [A000217, A000217.P10269402890581615239.a, A002262, A002262.P17823619022233514403.a, A025581, A025581.P16112744757063613497.a]

end A325006

/-! ## A325006.P8779682277117773843

`C(A161680(A004736(n+1)), A002260(n+1))`
-/

namespace A325006.P8779682277117773843
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A161680 (A004736 (n + 1)).toNat).toNat (A002260 (n + 1)).toNat

end

end A325006.P8779682277117773843

namespace A325006

/-- `C(A161680(A004736(n+1)), A002260(n+1))` -/
def P8779682277117773843.Spec : Prop :=
  ∀ n, (P8779682277117773843.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P706510499169200591

`C(A000217(A057554(2*(n+1))), A002260(n+1))`
-/

namespace A325006.P706510499169200591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000217 (A057554 (2 * (n + 1))).toNat).toNat (A002260 (n + 1)).toNat

end

end A325006.P706510499169200591

namespace A325006

/-- `C(A000217(A057554(2*(n+1))), A002260(n+1))` -/
def P706510499169200591.Spec : Prop :=
  ∀ n, (P706510499169200591.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P4790060522835009750

`A325004(n+1)-A325005(n+1)`
-/

namespace A325006.P4790060522835009750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325004 (n + 1) - A325005 (n + 1)

end

end A325006.P4790060522835009750

namespace A325006

/-- `A325004(n+1)-A325005(n+1)` -/
def P4790060522835009750.Spec : Prop :=
  ∀ n, P4790060522835009750.a n = A325006 (n + 1)

end A325006

/-! ## A325006.P9998258286782448425

`A325005(1+n)-A325007(n+1)`
-/

namespace A325006.P9998258286782448425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325005 (1 + n) - A325007 (n + 1)

end

end A325006.P9998258286782448425

namespace A325006

/-- `A325005(1+n)-A325007(n+1)` -/
def P9998258286782448425.Spec : Prop :=
  ∀ n, P9998258286782448425.a n = A325006 (n + 1)

end A325006

/-! ## A325006.P2285660458253420361

`(A325004(n+1)-A325007(n+1))/2`
-/

namespace A325006.P2285660458253420361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325004 (n + 1) - A325007 (n + 1) : ℚ) / 2

end

end A325006.P2285660458253420361

namespace A325006

/-- `(A325004(n+1)-A325007(n+1))/2` -/
def P2285660458253420361.Spec : Prop :=
  ∀ n, P2285660458253420361.a n = (A325006 (n + 1) : ℚ)

end A325006

/-! ## A325006.P15418096486556073801

`A325004(A000027(n+1))%A325005(n+1)`
-/

namespace A325006.P15418096486556073801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325004 (A000027 (n + 1)).toNat) (A325005 (n + 1))

end

end A325006.P15418096486556073801

namespace A325006

/-- `A325004(A000027(n+1))%A325005(n+1)` -/
def P15418096486556073801.Spec : Prop :=
  ∀ n, P15418096486556073801.a n = A325006 (n + 1)

end A325006

/-! ## A325006.P12147513237811496331

`C(C(A057555(2*(n+1)), 2), A057555(2*n+1))`
-/

namespace A325006.P12147513237811496331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (A057555 (2 * (n + 1))).toNat 2) (A057555 (2 * n + 1)).toNat

end

end A325006.P12147513237811496331

namespace A325006

/-- `C(C(A057555(2*(n+1)), 2), A057555(2*n+1))` -/
def P12147513237811496331.Spec : Prop :=
  ∀ n, (P12147513237811496331.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P6913957632870153658

`C(A000217(A057555(2*(n+1))-1), A002260(n+1))`
-/

namespace A325006.P6913957632870153658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000217 (A057555 (2 * (n + 1)) - 1).toNat).toNat (A002260 (n + 1)).toNat

end

end A325006.P6913957632870153658

namespace A325006

/-- `C(A000217(A057555(2*(n+1))-1), A002260(n+1))` -/
def P6913957632870153658.Spec : Prop :=
  ∀ n, (P6913957632870153658.a n : ℤ) = A325006 (n + 1)

end A325006

/-! ## A325006.P1219767907129577051

`C(C(A004736(n+1), 2), A080508(n+1))`
-/

namespace A325006.P1219767907129577051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (A004736 (n + 1)).toNat 2) (A080508 (n + 1)).toNat

end

end A325006.P1219767907129577051

namespace A325006

/-- `C(C(A004736(n+1), 2), A080508(n+1))` -/
def P1219767907129577051.Spec : Prop :=
  ∀ n, (P1219767907129577051.a n : ℤ) = A325006 (n + 1)

end A325006

/-!
# A325007: Array read by descending antidiagonals: A(n,k) is the number of achiral colorings of the facets of a regular n-dimensional orthotope using up to k colors.

The programs for A325007, there is no canonical definition to state claims against.
-/

/-! ## A325007.P787717942046844227

`A325005(1+n)-A325006(n+1)`
-/

namespace A325007.P787717942046844227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325005 (1 + n) - A325006 (n + 1)

end

end A325007.P787717942046844227

/-! ## A325007.P16727041501270889724

`A325004(n+1)-2*A325006(n+1)`
-/

namespace A325007.P16727041501270889724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325004 (n + 1) - 2 * A325006 (n + 1)

end

end A325007.P16727041501270889724

/-! ## A325007.P3858755404284191888

`A325005(n+1)+A057428(n)*A325006(n+1)`
-/

namespace A325007.P3858755404284191888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325005 (n + 1) + A057428 n * A325006 (n + 1)

end

end A325007.P3858755404284191888

/-! ## A325007.P4428723629452153157

`2*A325005(n+1)-A325004(n+1)`
-/

namespace A325007.P4428723629452153157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325005 (n + 1) - A325004 (n + 1)

end

end A325007.P4428723629452153157

/-! ## A325007.P7573087612639521914

`A098568(A099375(n)+n)-A325006(n+1)`
-/

namespace A325007.P7573087612639521914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098568 (A099375 n + (n : ℤ)).toNat - A325006 (n + 1)

end

end A325007.P7573087612639521914

/-! ## A325007.P14764907911501156638

`A098568(A038722(n+1)+A003056(n))-A325006(n+1)`
-/

namespace A325007.P14764907911501156638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098568 (A038722 (n + 1) + A003056 n).toNat - A325006 (n + 1)

end

end A325007.P14764907911501156638

/-! ## A325007.P10066821024875442334

`A325004(n+1)-A005843(A325006(n+1))`
-/

namespace A325007.P10066821024875442334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325004 (n + 1) - A005843 (A325006 (n + 1)).toNat

end

end A325007.P10066821024875442334

/-!
# A325008: Triangle read by rows: T(n,k) is the number of oriented colorings of the facets of a regular n-dimensional orthotope using exactly k colors. Row n has 2n columns.

The programs for A325008, there is no canonical definition to state claims against.
-/

/-! ## A325008.P7665947270745424551

`A325010(n+1)+A325009(n+1)`
-/

namespace A325008.P7665947270745424551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325010 (n + 1) + A325009 (n + 1)

end

end A325008.P7665947270745424551

/-! ## A325008.P467687225203532065

`A325011(n+1)+2*A325010(n+1)`
-/

namespace A325008.P467687225203532065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325011 (n + 1) + 2 * A325010 (n + 1)

end

end A325008.P467687225203532065

/-! ## A325008.P12958505269270751675

`A325009(n+1)+A325009(n+1)-A325011(n+1)`
-/

namespace A325008.P12958505269270751675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325009 (n + 1) + (A325009 (n + 1) - A325011 (n + 1))

end

end A325008.P12958505269270751675

/-! ## A325008.P15503509278831319332

`A325010(A000027(n+1))+A325011(n+1)+A325010(n+1)`
-/

namespace A325008.P15503509278831319332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325010 (A000027 (n + 1)).toNat + (A325011 (n + 1) + A325010 (n + 1))

end

end A325008.P15503509278831319332

/-! ## A325008.P10729701171080773691

`2*A325009(n+1)-A325011(n+1)`
-/

namespace A325008.P10729701171080773691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325009 (n + 1) - A325011 (n + 1)

end

end A325008.P10729701171080773691

/-!
# A325009: Triangle read by rows: T(n,k) is the number of unoriented colorings of the facets of a regular n-dimensional orthotope using exactly k colors. Row n has 2n columns.

The programs for A325009, there is no canonical definition to state claims against.
-/

/-! ## A325009.P8663104840570204392

`A325011(n+1)+A325010(n+1)`
-/

namespace A325009.P8663104840570204392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325011 (n + 1) + A325010 (n + 1)

end

end A325009.P8663104840570204392

/-! ## A325009.P11011857443650648784

`A325008(n+1)-A325010(n+1)`
-/

namespace A325009.P11011857443650648784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325008 (n + 1) - A325010 (n + 1)

end

end A325009.P11011857443650648784

/-! ## A325009.P16337204534294895075

`(A325011(n+1)+A325008(n+1))/2`
-/

namespace A325009.P16337204534294895075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325011 (n + 1) + A325008 (n + 1) : ℚ) / 2

end

end A325009.P16337204534294895075

/-! ## A325009.P1934096951671479803

`A325011(n+1)+A014682(A325008(n+1)-A325011(n+1))`
-/

namespace A325009.P1934096951671479803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325011 (n + 1) + A014682 (A325008 (n + 1) - A325011 (n + 1)).toNat

end

end A325009.P1934096951671479803

/-! ## A325009.P15842779320610982910

`A325011(n+1)+A038572(A325008(n+1)-A325011(n+1))`
-/

namespace A325009.P15842779320610982910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325011 (n + 1) + A038572 (A325008 (n + 1) - A325011 (n + 1)).toNat

end

end A325009.P15842779320610982910

/-!
# A325010: Triangle read by rows: T(n,k) is the number of chiral pairs of colorings of the facets of a regular n-dimensional orthotope using exactly k colors. Row n has 2n columns.

The programs for A325010, there is no canonical definition to state claims against.
-/

/-! ## A325010.P3750160111581972398

`A325008(1+n)-A325009(n+1)`
-/

namespace A325010.P3750160111581972398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325008 (1 + n) - A325009 (n + 1)

end

end A325010.P3750160111581972398

/-! ## A325010.P7549396375267723166

`A325009(1+n)-A325011(n+1)`
-/

namespace A325010.P7549396375267723166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325009 (1 + n) - A325011 (n + 1)

end

end A325010.P7549396375267723166

/-! ## A325010.P10296502183044940582

`(A325008(n+1)-A325011(n+1))/2`
-/

namespace A325010.P10296502183044940582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325008 (n + 1) - A325011 (n + 1) : ℚ) / 2

end

end A325010.P10296502183044940582

/-! ## A325010.P2597520728702638123

`A014682(A325008(n+1)-A325011(n+1))`
-/

namespace A325010.P2597520728702638123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A325008 (n + 1) - A325011 (n + 1)).toNat

end

end A325010.P2597520728702638123

/-! ## A325010.P11382316217338194438

`A038572(A325008(n+1)-A325011(n+1))`
-/

namespace A325010.P11382316217338194438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A325008 (n + 1) - A325011 (n + 1)).toNat

end

end A325010.P11382316217338194438

/-!
# A325011: Triangle read by rows: T(n,k) is the number of achiral colorings of the facets of a regular n-dimensional orthotope using exactly k colors. Row n has 2n columns.

The programs for A325011, there is no canonical definition to state claims against.
-/

/-! ## A325011.P12323588507076494415

`A325009(n+1)-A325010(n+1)`
-/

namespace A325011.P12323588507076494415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325009 (n + 1) - A325010 (n + 1)

end

end A325011.P12323588507076494415

/-! ## A325011.P15337870584073525476

`A325008(n+1)-2*A325010(n+1)`
-/

namespace A325011.P15337870584073525476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325008 (n + 1) - 2 * A325010 (n + 1)

end

end A325011.P15337870584073525476

/-! ## A325011.P11158068005552103762

`A325009(n+1)+A057428(n)*A325010(n+1)`
-/

namespace A325011.P11158068005552103762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325009 (n + 1) + A057428 n * A325010 (n + 1)

end

end A325011.P11158068005552103762

/-! ## A325011.P4145519242242861470

`A325009(n+1)+A325009(n+1)-A325008(n+1)`
-/

namespace A325011.P4145519242242861470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325009 (n + 1) + (A325009 (n + 1) - A325008 (n + 1))

end

end A325011.P4145519242242861470

/-! ## A325011.P16953088559322898635

`A325008(n+1)-A325010(n+1)-A325010(A000027(n+1))`
-/

namespace A325011.P16953088559322898635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325008 (n + 1) - A325010 (n + 1) - A325010 (A000027 (n + 1)).toNat

end

end A325011.P16953088559322898635

/-! ## A325011.P15504072937440340361

`2*A325009(n+1)-A325008(n+1)`
-/

namespace A325011.P15504072937440340361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325009 (n + 1) - A325008 (n + 1)

end

end A325011.P15504072937440340361

/-!
# A325012: Array read by descending antidiagonals: A(n,k) is the number of oriented colorings of the facets of a regular n-dimensional orthoplex using up to k colors.

The programs for A325012, there is no canonical definition to state claims against.
-/

/-! ## A325012.P13004386740065899569

`A325014(n+1)+A325013(n+1)`
-/

namespace A325012.P13004386740065899569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325014 (n + 1) + A325013 (n + 1)

end

end A325012.P13004386740065899569

/-! ## A325012.P244287830029322144

`A325015(n+1)+2*A325014(n+1)`
-/

namespace A325012.P244287830029322144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325015 (n + 1) + 2 * A325014 (n + 1)

end

end A325012.P244287830029322144

/-! ## A325012.P13498501359222535210

`2*A325013(n+1)-A325015(n+1)`
-/

namespace A325012.P13498501359222535210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325013 (n + 1) - A325015 (n + 1)

end

end A325012.P13498501359222535210

/-! ## A325012.P13742220369225543432

`A325014(A000027(n+1))+A325015(n+1)+A325014(n+1)`
-/

namespace A325012.P13742220369225543432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325014 (A000027 (n + 1)).toNat + (A325015 (n + 1) + A325014 (n + 1))

end

end A325012.P13742220369225543432

/-! ## A325012.P15273988443572653471

`A325013(A000027(n+1))+A325013(n+1)-A325015(n+1)`
-/

namespace A325012.P15273988443572653471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325013 (A000027 (n + 1)).toNat + (A325013 (n + 1) - A325015 (n + 1))

end

end A325012.P15273988443572653471

/-!
# A325013: Array read by descending antidiagonals: A(n,k) is the number of unoriented colorings of the facets of a regular n-dimensional orthoplex using up to k colors.

The programs for A325013, there is no canonical definition to state claims against.
-/

/-! ## A325013.P13314965607981088581

`A325015(n+1)+A325014(n+1)`
-/

namespace A325013.P13314965607981088581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325015 (n + 1) + A325014 (n + 1)

end

end A325013.P13314965607981088581

/-! ## A325013.P15362346634660794084

`A325012(n+1)-A325014(n+1)`
-/

namespace A325013.P15362346634660794084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325012 (n + 1) - A325014 (n + 1)

end

end A325013.P15362346634660794084

/-! ## A325013.P2582127889218402946

`(A325015(n+1)+A325012(n+1))/2`
-/

namespace A325013.P2582127889218402946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325015 (n + 1) + A325012 (n + 1) : ℚ) / 2

end

end A325013.P2582127889218402946

/-! ## A325013.P9158385383433418947

`A004525(A325015(n+1)+A325012(n+1))`
-/

namespace A325013.P9158385383433418947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A325015 (n + 1) + A325012 (n + 1)).toNat

end

end A325013.P9158385383433418947

/-! ## A325013.P10538171893844827952

`A004526(A325015(n+1)+A325012(n+1))`
-/

namespace A325013.P10538171893844827952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A325015 (n + 1) + A325012 (n + 1)).toNat

end

end A325013.P10538171893844827952

/-!
# A325014: Array read by descending antidiagonals: A(n,k) is the number of chiral pairs of colorings of the facets of a regular n-dimensional orthoplex using up to k colors.

The programs for A325014, there is no canonical definition to state claims against.
-/

/-! ## A325014.P16414460694657132357

`A325012(n+1)-A325013(n+1)`
-/

namespace A325014.P16414460694657132357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325012 (n + 1) - A325013 (n + 1)

end

end A325014.P16414460694657132357

/-! ## A325014.P7270829638323754779

`A325013(1+n)-A325015(n+1)`
-/

namespace A325014.P7270829638323754779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325013 (1 + n) - A325015 (n + 1)

end

end A325014.P7270829638323754779

/-! ## A325014.P2206997495152713715

`(A325012(n+1)-A325015(n+1))/2`
-/

namespace A325014.P2206997495152713715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325012 (n + 1) - A325015 (n + 1) : ℚ) / 2

end

end A325014.P2206997495152713715

/-! ## A325014.P14990104805355942359

`A325012(A000027(n+1))%A325013(n+1)`
-/

namespace A325014.P14990104805355942359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325012 (A000027 (n + 1)).toNat) (A325013 (n + 1))

end

end A325014.P14990104805355942359

/-! ## A325014.P1873078667172362450

`(A325012(n+1)+A000007(n))%A325013(n+1)`
-/

namespace A325014.P1873078667172362450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325012 (n + 1) + A000007 n) (A325013 (n + 1))

end

end A325014.P1873078667172362450

/-!
# A325015: Array read by descending antidiagonals: T(n,k) is the number of achiral colorings of the facets of a regular n-dimensional orthoplex using up to k colors.

The programs for A325015, there is no canonical definition to state claims against.
-/

/-! ## A325015.P15030356846459963297

`A325013(1+n)-A325014(n+1)`
-/

namespace A325015.P15030356846459963297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325013 (1 + n) - A325014 (n + 1)

end

end A325015.P15030356846459963297

/-! ## A325015.P22422569992305968

`2*A325013(n+1)-A325012(n+1)`
-/

namespace A325015.P22422569992305968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325013 (n + 1) - A325012 (n + 1)

end

end A325015.P22422569992305968

/-! ## A325015.P14725685214031280669

`A325012(n+1)-2*A325014(n+1)`
-/

namespace A325015.P14725685214031280669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325012 (n + 1) - 2 * A325014 (n + 1)

end

end A325015.P14725685214031280669

/-! ## A325015.P4946439763895452113

`A325013(A000027(n+1))-(A325012(n+1)-A325013(n+1))`
-/

namespace A325015.P4946439763895452113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325013 (A000027 (n + 1)).toNat - (A325012 (n + 1) - A325013 (n + 1))

end

end A325015.P4946439763895452113

/-! ## A325015.P2057572365652281566

`A325013(n+1)-(A325012(n+1)+A000007(n))%A325013(n+1)`
-/

namespace A325015.P2057572365652281566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325013 (n + 1) - Int.tmod (A325012 (n + 1) + A000007 n) (A325013 (n + 1))

end

end A325015.P2057572365652281566

/-!
# A325016: Triangle read by rows: T(n,k) is the number of oriented colorings of the facets of a regular n-dimensional orthoplex using exactly k colors. Row n has 2^n columns.

The programs for A325016, there is no canonical definition to state claims against.
-/

/-! ## A325016.P7274227677467030657

`A325018(n+1)+A325017(n+1)`
-/

namespace A325016.P7274227677467030657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325018 (n + 1) + A325017 (n + 1)

end

end A325016.P7274227677467030657

/-! ## A325016.P15444263608318398618

`A325019(n+1)+2*A325018(n+1)`
-/

namespace A325016.P15444263608318398618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325019 (n + 1) + 2 * A325018 (n + 1)

end

end A325016.P15444263608318398618

/-! ## A325016.P5735792516659365440

`2*A325017(n+1)-A325019(n+1)`
-/

namespace A325016.P5735792516659365440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325017 (n + 1) - A325019 (n + 1)

end

end A325016.P5735792516659365440

/-! ## A325016.P12223700017380603500

`A325018(A000027(n+1))+A325019(n+1)+A325018(n+1)`
-/

namespace A325016.P12223700017380603500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325018 (A000027 (n + 1)).toNat + (A325019 (n + 1) + A325018 (n + 1))

end

end A325016.P12223700017380603500

/-! ## A325016.P15017195932768094825

`A325017(A000027(n+1))+A325017(n+1)-A325019(n+1)`
-/

namespace A325016.P15017195932768094825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325017 (A000027 (n + 1)).toNat + (A325017 (n + 1) - A325019 (n + 1))

end

end A325016.P15017195932768094825

/-!
# A325017: Triangle read by rows: T(n,k) is the number of unoriented colorings of the facets of a regular n-dimensional orthoplex using exactly k colors. Row n has 2^n columns.

The programs for A325017, there is no canonical definition to state claims against.
-/

/-! ## A325017.P15232689579201132664

`A325019(1+n)+A325018(n+1)`
-/

namespace A325017.P15232689579201132664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325019 (1 + n) + A325018 (n + 1)

end

end A325017.P15232689579201132664

/-! ## A325017.P8894546413511765981

`A325016(n+1)-A325018(n+1)`
-/

namespace A325017.P8894546413511765981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325016 (n + 1) - A325018 (n + 1)

end

end A325017.P8894546413511765981

/-! ## A325017.P16193968449229471110

`(A325019(n+1)+A325016(n+1))/2`
-/

namespace A325017.P16193968449229471110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325019 (n + 1) + A325016 (n + 1) : ℚ) / 2

end

end A325017.P16193968449229471110

/-! ## A325017.P7060078948613843762

`A325016(n+1)+A057428(n)*A325018(n+1)`
-/

namespace A325017.P7060078948613843762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325016 (n + 1) + A057428 n * A325018 (n + 1)

end

end A325017.P7060078948613843762

/-! ## A325017.P16781121627179675322

`A001281(A325019(n+1)+A325016(n+1))`
-/

namespace A325017.P16781121627179675322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A325019 (n + 1) + A325016 (n + 1)).toNat

end

end A325017.P16781121627179675322

/-!
# A325018: Triangle read by rows: T(n,k) is the number of chiral pairs of colorings of the facets of a regular n-dimensional orthoplex using exactly k colors. Row n has 2^n columns.

The programs for A325018, there is no canonical definition to state claims against.
-/

/-! ## A325018.P11391248068572704191

`A325016(n+1)-A325017(n+1)`
-/

namespace A325018.P11391248068572704191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325016 (n + 1) - A325017 (n + 1)

end

end A325018.P11391248068572704191

/-! ## A325018.P6708382597646640492

`A325017(n+1)-A325019(n+1)`
-/

namespace A325018.P6708382597646640492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325017 (n + 1) - A325019 (n + 1)

end

end A325018.P6708382597646640492

/-! ## A325018.P11046661902880291886

`(A325016(n+1)-A325019(n+1))/2`
-/

namespace A325018.P11046661902880291886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325016 (n + 1) - A325019 (n + 1) : ℚ) / 2

end

end A325018.P11046661902880291886

/-! ## A325018.P9344677950946628020

`A001281(A325016(n+1)-A325019(n+1))`
-/

namespace A325018.P9344677950946628020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A325016 (n + 1) - A325019 (n + 1)).toNat

end

end A325018.P9344677950946628020

/-!
# A325019: Triangle read by rows: T(n,k) is the number of achiral colorings of the facets of a regular n-dimensional orthoplex using exactly k colors. Row n has 2^n columns.

The programs for A325019, there is no canonical definition to state claims against.
-/

/-! ## A325019.P11640207046365037501

`A325017(n+1)-A325018(n+1)`
-/

namespace A325019.P11640207046365037501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325017 (n + 1) - A325018 (n + 1)

end

end A325019.P11640207046365037501

/-! ## A325019.P12289936059120610390

`2*A325017(n+1)-A325016(n+1)`
-/

namespace A325019.P12289936059120610390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A325017 (n + 1) - A325016 (n + 1)

end

end A325019.P12289936059120610390

/-! ## A325019.P13960258584345501915

`A325016(n+1)-2*A325018(n+1)`
-/

namespace A325019.P13960258584345501915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325016 (n + 1) - 2 * A325018 (n + 1)

end

end A325019.P13960258584345501915

/-! ## A325019.P10821988935129373878

`A325017(n+1)+A057428(n)*A325018(n+1)`
-/

namespace A325019.P10821988935129373878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325017 (n + 1) + A057428 n * A325018 (n + 1)

end

end A325019.P10821988935129373878

/-! ## A325019.P11970124971202000535

`A325016(n+1)-A325018(n+1)-A325018(A000027(n+1))`
-/

namespace A325019.P11970124971202000535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325016 (n + 1) - A325018 (n + 1) - A325018 (A000027 (n + 1)).toNat

end

end A325019.P11970124971202000535

/-!
# A325021: Harmonic numbers m from A001599 such that m*(m-tau(m))/sigma(m) is an integer h, where k-tau(k) is the number of nondivisors of k (A049820), tau(k) is the number of divisors of k (A000005), and sigma(k) is the sum of the divisors of k (A000203).

The programs for A325021, there is no canonical definition to state claims against.
-/

/-! ## A325021.P16804011310576711196

`∩[A001599(n+1), A325020(n+1)]`
-/

namespace A325021.P16804011310576711196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001599 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325021.P16804011310576711196

/-! ## A325021.P8629662103092691408

`∩[A001599(n+1), A090777(n+1)]`
-/

namespace A325021.P8629662103092691408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001599 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325021.P8629662103092691408

/-! ## A325021.P1449443190238126569

`∩[A090777(n+1), A325020(n+1)]`
-/

namespace A325021.P1449443190238126569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325021.P1449443190238126569

/-! ## A325021.P15461107246792216340

`∩[A090777(n+1), A349476(n+1)]`
-/

namespace A325021.P15461107246792216340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325021.P15461107246792216340

/-! ## A325021.P3398685000332061187

`∩[A325020(n+1), A349476(n+1)]`
-/

namespace A325021.P3398685000332061187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325021.P3398685000332061187

/-!
# A325022: Harmonic numbers m from A001599 such that m*(m-tau(m))/sigma(m) is not an integer, where k-tau(k) = the number of nondivisors of k (A049820), tau(k) = the number of divisors of k (A000005) and sigma(k) = the sum of the divisors of k (A000203).

The programs for A325022, there is no canonical definition to state claims against.
-/

/-! ## A325022.P13832883374266689189

`A140798(lt[A325025(n+1), A017681(n+1)])`
-/

namespace A325022.P13832883374266689189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140798 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A325022.P13832883374266689189

/-! ## A325022.P6654722780838575323

`∩[A095301(n+1), A140798(n+1)]`
-/

namespace A325022.P6654722780838575323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325022.P6654722780838575323

/-! ## A325022.P7553611406282005989

`A140798(A187829(n+1))`
-/

namespace A325022.P7553611406282005989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140798 (A187829 (n + 1)).toNat

end

end A325022.P7553611406282005989

/-! ## A325022.P9363480871928925462

`A140798(A077168(n))`
-/

namespace A325022.P9363480871928925462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140798 (A077168 n).toNat

end

end A325022.P9363480871928925462

/-! ## A325022.P11614412415269791895

`A052410(A140798(n+1))`
-/

namespace A325022.P11614412415269791895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A140798 (n + 1)).toNat

end

end A325022.P11614412415269791895

/-!
# A325023: Multiperfect numbers m from A007691 such that m*(m-tau(m))/sigma(m) is an integer h, where k-tau(k) is the number of nondivisors of k (A049820) and sigma(k) is the sum of the divisors of k (A000203).

The programs for A325023, there is no canonical definition to state claims against.
-/

/-! ## A325023.P9139757201120993663

`∩[A007691(n+1), A325021(n+1)]`
-/

namespace A325023.P9139757201120993663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007691 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325021 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325023.P9139757201120993663

/-! ## A325023.P1004068944008337613

`∩[A325021(n+1), A325025(n+1)]`
-/

namespace A325023.P1004068944008337613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325023.P1004068944008337613

/-! ## A325023.P2187916543282349519

`A325025(lt[A057034(n+4), A352000(3*n+2)])`
-/

namespace A325023.P2187916543282349519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057034 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352000 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325025 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A325023.P2187916543282349519

/-! ## A325023.P2390113731801389284

`∩[A007691(n+1), A325020(n+1)]`
-/

namespace A325023.P2390113731801389284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007691 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325023.P2390113731801389284

/-! ## A325023.P8045841445208227259

`∩[A027598(n+1), A325025(n+1)]`
-/

namespace A325023.P8045841445208227259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027598 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325023.P8045841445208227259

/-!
# A325024: Multiply-perfect numbers m from A007691 such that m*(m-tau(m))/sigma(m) is not an integer where k-tau(k) is the number of the non-divisors of k (A049820) and sigma(k) is the sum of the divisors of k (A000203).

The programs for A325024, there is no canonical definition to state claims against.
-/

/-! ## A325024.P7380299740747427085

`A007691(A275893(n)+A063971(n+1))`
-/

namespace A325024.P7380299740747427085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007691 (A275893 n + A063971 (n + 1)).toNat

end

end A325024.P7380299740747427085

/-!
# A325025: Numbers that are multiperfect (A007691) and simultaneously harmonic (A001599).

The programs for A325025, there is no canonical definition to state claims against.
-/

/-! ## A325025.P5468794260588890453

`∩[A001599(n+1), A007691(n+1)]`
-/

namespace A325025.P5468794260588890453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001599 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007691 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325025.P5468794260588890453

/-! ## A325025.P15932233605816128354

`∪[A325023(n+1), A340864(n+1)]`
-/

namespace A325025.P15932233605816128354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325023 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325025.P15932233605816128354

/-! ## A325025.P7820319855507517394

`∪[A336702(n+1), A340864(n+1)]`
-/

namespace A325025.P7820319855507517394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325025.P7820319855507517394

/-! ## A325025.P12482743606956447264

`∩[A001599(n+1), A282775(n+1)]`
-/

namespace A325025.P12482743606956447264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001599 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325025.P12482743606956447264

/-! ## A325025.P9118120231887106717

`∩[A007691(n+1), A349476(n+1)]`
-/

namespace A325025.P9118120231887106717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007691 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325025.P9118120231887106717

/-!
# A325026: Multiperfect numbers from A007691 that are not harmonic (A001599).

The programs for A325026, there is no canonical definition to state claims against.
-/

/-! ## A325026.P14867640592909696267

`A325024(eq[A007949(2*n+3), A011845(n)])`
-/

namespace A325026.P14867640592909696267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011845 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325024 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A325026.P14867640592909696267

/-!
# A325027: Triangle read by rows: T(n,k), 0 <= k < n, is the least m minimizing the number of intervals [a,a+1) or [ma,m(a+1)) that must be XORed together to form the interval [k,n).

The programs for A325027, there is no canonical definition to state claims against.
-/

/-! ## A325027.P1153057710260726270

`A304036(A221623(n+1))`
-/

namespace A325027.P1153057710260726270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304036 (A221623 (n + 1)).toNat

end

end A325027.P1153057710260726270

/-! ## A325027.P2201269935111786650

`A365484((n+1)^A082601(n))`
-/

namespace A325027.P2201269935111786650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365484 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A082601 n : ℤ))).toNat

end

end A325027.P2201269935111786650

/-! ## A325027.P15121275704042840997

`A186714(A125800(n))+A025581(n)`
-/

namespace A325027.P15121275704042840997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186714 (A125800 n).toNat + A025581 n

end

end A325027.P15121275704042840997

/-! ## A325027.P11465355704614317124

`gcd(A001222(A183159(n)), A120108(n))`
-/

namespace A325027.P11465355704614317124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A183159 n).toNat) (A120108 n)

end

end A325027.P11465355704614317124

/-! ## A325027.P7712655678996879697

`A166556(n)+C(A213028(n), A223453(n+5))`
-/

namespace A325027.P7712655678996879697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166556 n + (Nat.choose (A213028 n).toNat (A223453 (n + 5)).toNat : ℤ)

end

end A325027.P7712655678996879697

/-!
# A325028: Triangle read by rows: T(n,k), 0 <= k < n, is the number of intervals [a,a+1) or [ma,m(a+1)) that must be XORed together to form the interval [k,n), where m = A325027(n,k).

The programs for A325028, there is no canonical definition to state claims against.
-/

/-! ## A325028.P6856022150972875766

`A014963(A321312(n)%A089688(n)+1)`
-/

namespace A325028.P6856022150972875766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (Int.tmod (A321312 n) (A089688 n) + 1).toNat

end

end A325028.P6856022150972875766

/-! ## A325028.P257032898936147631

`ceil(A342866(A055248(n)²)/2)`
-/

namespace A325028.P257032898936147631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A342866 (A055248 n ^ 2).toNat : ℚ) / 2⌉

end

end A325028.P257032898936147631

/-! ## A325028.P11033456132477875180

`A003056(A342866(A055248(n)²))`
-/

namespace A325028.P11033456132477875180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A342866 (A055248 n ^ 2).toNat).toNat

end

end A325028.P11033456132477875180

/-! ## A325028.P14646310690798518057

`A378122(A208510(n+1)%A084007(n+2))`
-/

namespace A325028.P14646310690798518057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378122 (Int.tmod (A208510 (n + 1)) (A084007 (n + 2))).toNat

end

end A325028.P14646310690798518057

/-! ## A325028.P6187266675868169725

`A040364(A080249(n))`
-/

namespace A325028.P6187266675868169725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040364 (A080249 n).toNat

end

end A325028.P6187266675868169725

/-!
# A325029: a(n) = Sum_{d|n} (sigma(d)*pod(d)) where sigma(k) = the sum of the divisors of k (A000203) and pod(k) = the product of the divisors of k (A007955).

The programs for A325029, the canonical program `A325029.P4628846645095365789` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325029 has offset 1).

The definition of A325029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5039 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325029.P4628846645095365789

`∑{d}[1+n, A076722(#)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A325029

/-- `∑{d}[1+n, A076722(#)]` -/
def P4628846645095365789.Spec : Prop :=
  ∀ n, P4628846645095365789.a n = A325029 (n + 1)

theorem P4628846645095365789.correct : P4628846645095365789.Spec := by
  intro n
  simp only [A325029, Nat.add_sub_cancel]

end A325029

/-! ## A325029.P12214451616141176221

`∑{d}[n+1, #*A220846(#)]`
-/

namespace A325029.P12214451616141176221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A220846 d

end

end A325029.P12214451616141176221

namespace A325029

/-- `∑{d}[n+1, #*A220846(#)]` -/
def P12214451616141176221.Spec : Prop :=
  ∀ n, P12214451616141176221.a n = A325029 (n + 1)

end A325029

/-! ## A325029.P8016534144197572296

`∑{d}[n+1, A000203(#)*A007955(#)]`
-/

namespace A325029.P8016534144197572296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A007955 d

end

end A325029.P8016534144197572296

namespace A325029

/-- `∑{d}[n+1, A000203(#)*A007955(#)]` -/
def P8016534144197572296.Spec : Prop :=
  ∀ n, P8016534144197572296.a n = A325029 (n + 1)

end A325029

/-!
# A325030: a(n) = Product_{d|n} (sigma(d)*pod(d)) where sigma(k) = the sum of the divisors of k (A000203) and pod(k) = the product of the divisors of k (A007955).

The programs for A325030, the canonical program `A325030.P6646308341091855978` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325030 has offset 1).

The definition of A325030 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A206032, A266265, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A325030.P6646308341091855978

`A206032(n+1)*A266265(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325030

/-- `A206032(n+1)*A266265(n+1)` -/
def P6646308341091855978.Spec : Prop :=
  ∀ n, P6646308341091855978.a n = A325030 (n + 1)

theorem P6646308341091855978.correct : P6646308341091855978.Spec := by
  intro n
  simp only [A325030, Nat.add_sub_cancel]

end A325030

/-! ## A325030.P12339982108871494833

`∏{d}[1+n, A076722(#)]`
-/

namespace A325030.P12339982108871494833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A076722 d

end

end A325030.P12339982108871494833

namespace A325030

/-- `∏{d}[1+n, A076722(#)]` -/
def P12339982108871494833.Spec : Prop :=
  ∀ n, P12339982108871494833.a n = A325030 (n + 1)

end A325030

/-! ## A325030.P3066303405104082869

`A322672(n+1)*A324980(n+1)`
-/

namespace A325030.P3066303405104082869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322672 (n + 1) * A324980 (n + 1)

end

end A325030.P3066303405104082869

namespace A325030

/-- `A322672(n+1)*A324980(n+1)` -/
def P3066303405104082869.Spec : Prop :=
  ∀ n, P3066303405104082869.a n = A325030 (n + 1)

end A325030

/-! ## A325030.P17685774643363285751

`A334731(n+1)*A334809(n+1)`
-/

namespace A325030.P17685774643363285751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334731 (n + 1) * A334809 (n + 1)

end

end A325030.P17685774643363285751

namespace A325030

/-- `A334731(n+1)*A334809(n+1)` -/
def P17685774643363285751.Spec : Prop :=
  ∀ n, P17685774643363285751.a n = A325030 (n + 1)

end A325030

/-! ## A325030.P7659561528262970640

`∏{d}[n+1, A306682(#)]*A334809(n+1)`
-/

namespace A325030.P7659561528262970640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A306682 d) * A334809 (n + 1)

end

end A325030.P7659561528262970640

namespace A325030

/-- `∏{d}[n+1, A306682(#)]*A334809(n+1)` -/
def P7659561528262970640.Spec : Prop :=
  ∀ n, P7659561528262970640.a n = A325030 (n + 1)

end A325030

/-!
# A325031: Numbers divisible by all prime indices of their prime indices.

The programs for A325031, there is no canonical definition to state claims against.
-/

/-! ## A325031.P17401252214053183329

`lt[A111008(n), A000005(A110970(n+1))]`
-/

namespace A325031.P17401252214053183329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111008 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A110970 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325031.P17401252214053183329

/-!
# A325032: Product of products of the multisets of prime indices of each prime index of n.

The programs for A325032, the canonical program `A325032.P537868440864324573` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325032 has offset 1).

The definition of A325032 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325032.P537868440864324573

`A003963(A003963(1+n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325032

/-- `A003963(A003963(1+n))` -/
def P537868440864324573.Spec : Prop :=
  ∀ n, P537868440864324573.a n = A325032 (n + 1)

theorem P537868440864324573.correct : P537868440864324573.Spec := by
  intro n
  simp only [A325032, Nat.add_sub_cancel]

end A325032

/-! ## A325032.P8396816075510497072

`A064553(A064989(A064553(A064989(n+1))))`
-/

namespace A325032.P8396816075510497072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (A064989 (A064553 (A064989 (n + 1)).toNat).toNat).toNat

end

end A325032.P8396816075510497072

namespace A325032

/-- `A064553(A064989(A064553(A064989(n+1))))` -/
def P8396816075510497072.Spec : Prop :=
  ∀ n, P8396816075510497072.a n = A325032 (n + 1)

end A325032

/-! ## A325032.P16775677784590010137

`A357984(A064988(A357984(A064988(n+1))))`
-/

namespace A325032.P16775677784590010137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357984 (A064988 (A357984 (A064988 (n + 1)).toNat).toNat).toNat

end

end A325032.P16775677784590010137

namespace A325032

/-- `A357984(A064988(A357984(A064988(n+1))))` -/
def P16775677784590010137.Spec : Prop :=
  ∀ n, P16775677784590010137.a n = A325032 (n + 1)

end A325032

/-! ## A325032.P8978412172652360645

`A290106(A064549(A290106(A064549(n+1))))`
-/

namespace A325032.P8978412172652360645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290106 (A064549 (A290106 (A064549 (n + 1)).toNat).toNat).toNat

end

end A325032.P8978412172652360645

namespace A325032

/-- `A290106(A064549(A290106(A064549(n+1))))` -/
def P8978412172652360645.Spec : Prop :=
  ∀ n, P8978412172652360645.a n = A325032 (n + 1)

end A325032

/-! ## A325032.P5484243195151019407

`A243499(A156552(A243499(A156552(n+1))))`
-/

namespace A325032.P5484243195151019407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243499 (A156552 (A243499 (A156552 (n + 1)).toNat).toNat).toNat

end

end A325032.P5484243195151019407

namespace A325032

/-- `A243499(A156552(A243499(A156552(n+1))))` -/
def P5484243195151019407.Spec : Prop :=
  ∀ n, P5484243195151019407.a n = A325032 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5484243195151019407.correct : P5484243195151019407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A325032] [A325032.P5484243195151019407.a, A325032.P537868440864324573.a] [A003963, A003963.P6853423646423809573.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A000120, A000120.P2816527436160941581.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a, A005187, A005187.P3874015513960485494.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a]

end A325032

/-!
# A325033: Sum of sums of the multisets of prime indices of each prime index of n.

The programs for A325033, the canonical program `A325033.P13529846871965155427` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325033 has offset 1).

The definition of A325033 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325033.P13529846871965155427

`A056239(A003963(1+n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325033

/-- `A056239(A003963(1+n))` -/
def P13529846871965155427.Spec : Prop :=
  ∀ n, P13529846871965155427.a n = A325033 (n + 1)

theorem P13529846871965155427.correct : P13529846871965155427.Spec := by
  intro n
  simp only [A325033, Nat.add_sub_cancel]

end A325033

/-! ## A325033.P11704042563796271820

`∑{d}[A003963(n+1), A297109(#)]`
-/

namespace A325033.P11704042563796271820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A297109 d

end

end A325033.P11704042563796271820

namespace A325033

/-- `∑{d}[A003963(n+1), A297109(#)]` -/
def P11704042563796271820.Spec : Prop :=
  ∀ n, P11704042563796271820.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P9108301087803222397

`A316436(2*A003963(n+1))-1`
-/

namespace A325033.P9108301087803222397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316436 (2 * A003963 (n + 1)).toNat - 1

end

end A325033.P9108301087803222397

namespace A325033

/-- `A316436(2*A003963(n+1))-1` -/
def P9108301087803222397.Spec : Prop :=
  ∀ n, P9108301087803222397.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P7652900018207218477

`A318995(A003963(n+1))+A302242(n+1)`
-/

namespace A325033.P7652900018207218477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (A003963 (n + 1)).toNat + A302242 (n + 1)

end

end A325033.P7652900018207218477

namespace A325033

/-- `A318995(A003963(n+1))+A302242(n+1)` -/
def P7652900018207218477.Spec : Prop :=
  ∀ n, P7652900018207218477.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P8057695850020033578

`A325032(n+1)-A325036(A003963(n+1))`
-/

namespace A325033.P8057695850020033578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325032 (n + 1) - A325036 (A003963 (n + 1)).toNat

end

end A325033.P8057695850020033578

namespace A325033

/-- `A325032(n+1)-A325036(A003963(n+1))` -/
def P8057695850020033578.Spec : Prop :=
  ∀ n, P8057695850020033578.a n = A325033 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8057695850020033578.correct : P8057695850020033578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A325033] [A325033.P8057695850020033578.a, A325033.P13529846871965155427.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A325032, A325032.P537868440864324573.a, A325036, A325036.P14148753285896189603.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a]

end A325033

/-! ## A325033.P9422387513147425011

`A346698(A003963(n+1)²)`
-/

namespace A325033.P9422387513147425011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A003963 (n + 1) ^ 2).toNat

end

end A325033.P9422387513147425011

namespace A325033

/-- `A346698(A003963(n+1)²)` -/
def P9422387513147425011.Spec : Prop :=
  ∀ n, P9422387513147425011.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P10928251752514477732

`A346700(A003963(1+n)²)`
-/

namespace A325033.P10928251752514477732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346700 (A003963 (1 + n) ^ 2).toNat

end

end A325033.P10928251752514477732

namespace A325033

/-- `A346700(A003963(1+n)²)` -/
def P10928251752514477732.Spec : Prop :=
  ∀ n, P10928251752514477732.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P18329907779936968935

`A346699(A003963(n+1)²)`
-/

namespace A325033.P18329907779936968935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346699 (A003963 (n + 1) ^ 2).toNat

end

end A325033.P18329907779936968935

namespace A325033

/-- `A346699(A003963(n+1)²)` -/
def P18329907779936968935.Spec : Prop :=
  ∀ n, P18329907779936968935.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P1313629576593223221

`A346697(A003963(n+1)^2)`
-/

namespace A325033.P1313629576593223221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346697 (A003963 (n + 1) ^ 2).toNat

end

end A325033.P1313629576593223221

namespace A325033

/-- `A346697(A003963(n+1)^2)` -/
def P1313629576593223221.Spec : Prop :=
  ∀ n, P1313629576593223221.a n = A325033 (n + 1)

end A325033

/-! ## A325033.P16417632880942727900

`A346698(A003963((n+1)²))`
-/

namespace A325033.P16417632880942727900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A003963 ((n + 1) ^ 2)).toNat

end

end A325033.P16417632880942727900

namespace A325033

/-- `A346698(A003963((n+1)²))` -/
def P16417632880942727900.Spec : Prop :=
  ∀ n, P16417632880942727900.a n = A325033 (n + 1)

end A325033

/-!
# A325034: Sum of products of the multisets of prime indices of each prime index of n.

The programs for A325034, there is no canonical definition to state claims against.
-/

/-! ## A325034.P6904646167648423824

`∑{e}[A181821(1+n), A003963(#)]`
-/

namespace A325034.P6904646167648423824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A003963 (Nat.factorization (f1 n).natAbs p)

end

end A325034.P6904646167648423824

/-! ## A325034.P2507643109262666135

`∑{e}[A304660(1+n), A003963(#)]`
-/

namespace A325034.P2507643109262666135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304660 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A003963 (Nat.factorization (f1 n).natAbs p)

end

end A325034.P2507643109262666135

/-! ## A325034.P13189757343334840626

`∑{e}[A181821(n+1), A064553(A064989(#))]`
-/

namespace A325034.P13189757343334840626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A064553 (A064989 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A325034.P13189757343334840626

/-! ## A325034.P17394738456329567212

`∑{e}[A181821(n+1), A005361(A181821(#))]`
-/

namespace A325034.P17394738456329567212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A005361 (A181821 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A325034.P17394738456329567212

/-! ## A325034.P16088360505656568371

`∑{e}[A181821(n+1), A225395(A102631(#))]`
-/

namespace A325034.P16088360505656568371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A225395 (A102631 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A325034.P16088360505656568371

/-!
# A325035: Product of sums of the multisets of prime indices of each prime index of 2 * n + 1.

The programs for A325035, there is no canonical definition to state claims against.
-/

/-! ## A325035.P16941547381586423245

`∏{e}[A181821(2*n+1), A056239(#)]`
-/

namespace A325035.P16941547381586423245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A056239 (Nat.factorization (f1 n).natAbs p)

end

end A325035.P16941547381586423245

/-! ## A325035.P11527193046735810917

`∏{e}[A304660(2*n+1), A056239(#)]`
-/

namespace A325035.P11527193046735810917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304660 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A056239 (Nat.factorization (f1 n).natAbs p)

end

end A325035.P11527193046735810917

/-! ## A325035.P722406479842560165

`∏{e}[A181821(2*n+1), A001222(A181821(#))]`
-/

namespace A325035.P722406479842560165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 (A181821 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A325035.P722406479842560165

/-! ## A325035.P7832778284138527786

`∏{e}[A304660(2*n+1), A001222(A304660(#))]`
-/

namespace A325035.P7832778284138527786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304660 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 (A304660 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A325035.P7832778284138527786

/-! ## A325035.P7517292283634386468

`A055642(and(A224190(2*(n+1)), A288337(n)))`
-/

namespace A325035.P7517292283634386468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (Int.land (A224190 (2 * (n + 1))) (A288337 n)).toNat

end

end A325035.P7517292283634386468

/-!
# A325036: Difference between product and sum of prime indices of n.

The programs for A325036, the canonical program `A325036.P14148753285896189603` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325036 has offset 1).

The definition of A325036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A325036.P14148753285896189603

`A003963(n+1)-A056239(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325036

/-- `A003963(n+1)-A056239(n+1)` -/
def P14148753285896189603.Spec : Prop :=
  ∀ n, P14148753285896189603.a n = A325036 (n + 1)

theorem P14148753285896189603.correct : P14148753285896189603.Spec := by
  intro n
  simp only [A325036, Nat.add_sub_cancel]

end A325036

/-! ## A325036.P12744000202028411352

`A380344(n+1)+A331415(n+1)`
-/

namespace A325036.P12744000202028411352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380344 (n + 1) + A331415 (n + 1)

end

end A325036.P12744000202028411352

namespace A325036

/-- `A380344(n+1)+A331415(n+1)` -/
def P12744000202028411352.Spec : Prop :=
  ∀ n, P12744000202028411352.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12744000202028411352.correct : P12744000202028411352.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P12744000202028411352.a, A325036.P14148753285896189603.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A331415, A331415.P4846081659728035053.a, A380344, A380344.P8003750175292629096.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P16476443574100986268

`2*A003963(n+1)-A379681(n+1)`
-/

namespace A325036.P16476443574100986268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003963 (n + 1) - A379681 (n + 1)

end

end A325036.P16476443574100986268

namespace A325036

/-- `2*A003963(n+1)-A379681(n+1)` -/
def P16476443574100986268.Spec : Prop :=
  ∀ n, P16476443574100986268.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16476443574100986268.correct : P16476443574100986268.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P16476443574100986268.a, A325036.P14148753285896189603.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A379681, A379681.P11517682224062848711.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P5667896029247698925

`A379681(n+1)-2*A056239(n+1)`
-/

namespace A325036.P5667896029247698925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379681 (n + 1) - 2 * A056239 (n + 1)

end

end A325036.P5667896029247698925

namespace A325036

/-- `A379681(n+1)-2*A056239(n+1)` -/
def P5667896029247698925.Spec : Prop :=
  ∀ n, P5667896029247698925.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5667896029247698925.correct : P5667896029247698925.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P5667896029247698925.a, A325036.P14148753285896189603.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A379681, A379681.P11517682224062848711.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P18303083741511147030

`A003963(n+1)-∑{d}[1+n, A297109(#)]`
-/

namespace A325036.P18303083741511147030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - ∑ d ∈ Nat.divisors (f1 n), A297109 d

end

end A325036.P18303083741511147030

namespace A325036

/-- `A003963(n+1)-∑{d}[1+n, A297109(#)]` -/
def P18303083741511147030.Spec : Prop :=
  ∀ n, P18303083741511147030.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P15072232735024268390

`A003963(n+1)-(A316436(2*(n+1))-1)`
-/

namespace A325036.P15072232735024268390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A316436 (2 * (n + 1)) - 1)

end

end A325036.P15072232735024268390

namespace A325036

/-- `A003963(n+1)-(A316436(2*(n+1))-1)` -/
def P15072232735024268390.Spec : Prop :=
  ∀ n, P15072232735024268390.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P10683654698024274208

`A064553(A064989(n+1))-A056239(n+1)`
-/

namespace A325036.P10683654698024274208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (A064989 (n + 1)).toNat - A056239 (n + 1)

end

end A325036.P10683654698024274208

namespace A325036

/-- `A064553(A064989(n+1))-A056239(n+1)` -/
def P10683654698024274208.Spec : Prop :=
  ∀ n, P10683654698024274208.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P4136525418037626843

`A003963(n+1)-A304739(A064664(n+1))`
-/

namespace A325036.P4136525418037626843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - A304739 (A064664 (n + 1)).toNat

end

end A325036.P4136525418037626843

namespace A325036

/-- `A003963(n+1)-A304739(A064664(n+1))` -/
def P4136525418037626843.Spec : Prop :=
  ∀ n, P4136525418037626843.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P1821635535626155201

`A003963(n+1)+A001057(2*A056239(n+1))`
-/

namespace A325036.P1821635535626155201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + A001057 (2 * A056239 (n + 1)).toNat

end

end A325036.P1821635535626155201

namespace A325036

/-- `A003963(n+1)+A001057(2*A056239(n+1))` -/
def P1821635535626155201.Spec : Prop :=
  ∀ n, P1821635535626155201.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P12341167342024275402

`A003963(n+1)-(A318995(n+1)+Δ[A022559(n)])`
-/

namespace A325036.P12341167342024275402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A318995 (n + 1) + (f1 (n + 1) - f1 n))

end

end A325036.P12341167342024275402

namespace A325036

/-- `A003963(n+1)-(A318995(n+1)+Δ[A022559(n)])` -/
def P12341167342024275402.Spec : Prop :=
  ∀ n, P12341167342024275402.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P15274681485630021041

`A001222(n+1)+A003963(n+1)-A318994(n+1)`
-/

namespace A325036.P15274681485630021041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A003963 (n + 1) - A318994 (n + 1))

end

end A325036.P15274681485630021041

namespace A325036

/-- `A001222(n+1)+A003963(n+1)-A318994(n+1)` -/
def P15274681485630021041.Spec : Prop :=
  ∀ n, P15274681485630021041.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P6557615794963800853

`A003963(n+1)-(A318995(n+1)+A001222(n+1))`
-/

namespace A325036.P6557615794963800853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A318995 (n + 1) + A001222 (n + 1))

end

end A325036.P6557615794963800853

namespace A325036

/-- `A003963(n+1)-(A318995(n+1)+A001222(n+1))` -/
def P6557615794963800853.Spec : Prop :=
  ∀ n, P6557615794963800853.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P7591805545331607206

`A003963(n+1)+A325794(n+1)-A000005(n+1)`
-/

namespace A325036.P7591805545331607206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) + (A325794 (n + 1) - A000005 (n + 1))

end

end A325036.P7591805545331607206

namespace A325036

/-- `A003963(n+1)+A325794(n+1)-A000005(n+1)` -/
def P7591805545331607206.Spec : Prop :=
  ∀ n, P7591805545331607206.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7591805545331607206.correct : P7591805545331607206.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P7591805545331607206.a, A325036.P14148753285896189603.a] [A000005, A000005.P16091521709108585461.a, A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A325794, A325794.P1593222624152160603.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A051731, A051731.P11318043630102858095.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000007, A000007.P6599383543502402472.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A048158, A048158.P1757030368331788429.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P15034043574441250789

`A003963(n+1)-(A339823(n+1)+A000523(n+1))`
-/

namespace A325036.P15034043574441250789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A339823 (n + 1) + A000523 (n + 1))

end

end A325036.P15034043574441250789

namespace A325036

/-- `A003963(n+1)-(A339823(n+1)+A000523(n+1))` -/
def P15034043574441250789.Spec : Prop :=
  ∀ n, P15034043574441250789.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15034043574441250789.correct : P15034043574441250789.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P15034043574441250789.a, A325036.P14148753285896189603.a] [A000523, A000523.P3314682526375882520.a, A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A339823, A339823.P7188446837761765173.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P15944437936087096451

`A003963(n+1)-(A334201(n+1)+A061395(n+1))`
-/

namespace A325036.P15944437936087096451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A334201 (n + 1) + A061395 (n + 1))

end

end A325036.P15944437936087096451

namespace A325036

/-- `A003963(n+1)-(A334201(n+1)+A061395(n+1))` -/
def P15944437936087096451.Spec : Prop :=
  ∀ n, P15944437936087096451.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15944437936087096451.correct : P15944437936087096451.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P15944437936087096451.a, A325036.P14148753285896189603.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A334201, A334201.P4094470148935734367.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A070939, A070939.P14677302147902843740.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P5363127544528911152

`A003963(n+1)-(A339896(n+1)+A339894(n+1))`
-/

namespace A325036.P5363127544528911152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A339896 (n + 1) + A339894 (n + 1))

end

end A325036.P5363127544528911152

namespace A325036

/-- `A003963(n+1)-(A339896(n+1)+A339894(n+1))` -/
def P5363127544528911152.Spec : Prop :=
  ∀ n, P5363127544528911152.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5363127544528911152.correct : P5363127544528911152.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P5363127544528911152.a, A325036.P14148753285896189603.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A339894, A339894.P9202660857362270704.a, A339896, A339896.P16852048549527834821.a, A000523, A000523.P3314682526375882520.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A122111, A122111.P18124015185857335041.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P7240162440013570942

`A075254(n+1)+A380344(n+1)-A380345(n+1)`
-/

namespace A325036.P7240162440013570942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (n + 1) + (A380344 (n + 1) - A380345 (n + 1))

end

end A325036.P7240162440013570942

namespace A325036

/-- `A075254(n+1)+A380344(n+1)-A380345(n+1)` -/
def P7240162440013570942.Spec : Prop :=
  ∀ n, P7240162440013570942.a n = A325036 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7240162440013570942.correct : P7240162440013570942.Spec := by
  sequence_tactic Tactics.unfold_references [A325036] [A325036.P7240162440013570942.a, A325036.P14148753285896189603.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A075254, A075254.P6422447875050144596.a, A380344, A380344.P8003750175292629096.a, A380345, A380345.P3416860299638001481.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a] {features := ["zpow", "choose"]}

end A325036

/-! ## A325036.P7677596034887136910

`A003963(n+1)-(A258851(n+1)-A278510(n+1))`
-/

namespace A325036.P7677596034887136910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - (A258851 (n + 1) - A278510 (n + 1))

end

end A325036.P7677596034887136910

namespace A325036

/-- `A003963(n+1)-(A258851(n+1)-A278510(n+1))` -/
def P7677596034887136910.Spec : Prop :=
  ∀ n, P7677596034887136910.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P9994499212484825012

`A156061(n+1)*A290106(n+1)-A056239(n+1)`
-/

namespace A325036.P9994499212484825012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156061 (n + 1) * A290106 (n + 1) - A056239 (n + 1)

end

end A325036.P9994499212484825012

namespace A325036

/-- `A156061(n+1)*A290106(n+1)-A056239(n+1)` -/
def P9994499212484825012.Spec : Prop :=
  ∀ n, P9994499212484825012.a n = A325036 (n + 1)

end A325036

/-! ## A325036.P17906534868058034495

`A290103(n+1)*A290104(n+1)-A056239(n+1)`
-/

namespace A325036.P17906534868058034495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (n + 1) * A290104 (n + 1) - A056239 (n + 1)

end

end A325036.P17906534868058034495

namespace A325036

/-- `A290103(n+1)*A290104(n+1)-A056239(n+1)` -/
def P17906534868058034495.Spec : Prop :=
  ∀ n, P17906534868058034495.a n = A325036 (n + 1)

end A325036

/-!
# A325037: Heinz numbers of integer partitions whose product of parts is greater than their sum.

The programs for A325037, the canonical program `A325037.P8489955718019130323` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325037 has offset 1).

The definition of A325037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7204 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325037.P13005639982588424868

`lt[0, A325036(1+n)]+1`
-/

namespace A325037.P13005639982588424868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A325037.P13005639982588424868

namespace A325037

/-- `lt[0, A325036(1+n)]+1` -/
def P13005639982588424868.Spec : Prop :=
  ∀ n, (P13005639982588424868.a n : ℤ) = A325037 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13005639982588424868.correct : P13005639982588424868.Spec := by
  sequence_tactic Tactics.window7_closers_references [A325037] [A325037.P13005639982588424868.f1, A325037.P13005639982588424868.f2, A325037.P13005639982588424868.a, A325037.P8489955718019130323.f1, A325037.P8489955718019130323.f2, A325037.P8489955718019130323.a] [A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A325036, A325036.P14148753285896189603.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A029837, A029837.P1050578713049589.a, A070939, A070939.P14677302147902843740.a, A087207, A087207.P11502774318173954539.a]

end A325037

/-! ## A325037.P16616113993907875148

`∩[A379721(n+1), A379722(n+1)]`
-/

namespace A325037.P16616113993907875148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325037.P16616113993907875148

namespace A325037

/-- `∩[A379721(n+1), A379722(n+1)]` -/
def P16616113993907875148.Spec : Prop :=
  ∀ n, (P16616113993907875148.a n : ℤ) = A325037 (n + 1)

end A325037

/-! ## A325037.P8489955718019130323

`lt[A056239(n+1), A003963(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325037

/-- `lt[A056239(n+1), A003963(n+1)]+1` -/
def P8489955718019130323.Spec : Prop :=
  ∀ n, (P8489955718019130323.a n : ℤ) = A325037 (n + 1)

theorem P8489955718019130323.correct : P8489955718019130323.Spec := by
  intro n
  simp only [A325037, Nat.add_sub_cancel]

end A325037

/-! ## A325037.P10751802133171593247

`lt[A056239(n+1), A064553(A064989(n+1))]+1`
-/

namespace A325037.P10751802133171593247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (A064989 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A325037.P10751802133171593247

namespace A325037

/-- `lt[A056239(n+1), A064553(A064989(n+1))]+1` -/
def P10751802133171593247.Spec : Prop :=
  ∀ n, (P10751802133171593247.a n : ℤ) = A325037 (n + 1)

end A325037

/-! ## A325037.P7882194210004561472

`lt[A318995(n+1)+A001222(n+1), A003963(n+1)]+1`
-/

namespace A325037.P7882194210004561472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (n + 1) + A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A325037.P7882194210004561472

namespace A325037

/-- `lt[A318995(n+1)+A001222(n+1), A003963(n+1)]+1` -/
def P7882194210004561472.Spec : Prop :=
  ∀ n, (P7882194210004561472.a n : ℤ) = A325037 (n + 1)

end A325037

/-! ## A325037.P4971033311330705684

`lt[A318994(n+1)-A001222(n+1), A003963(n+1)]+1`
-/

namespace A325037.P4971033311330705684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318994 (n + 1) - A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A325037.P4971033311330705684

namespace A325037

/-- `lt[A318994(n+1)-A001222(n+1), A003963(n+1)]+1` -/
def P4971033311330705684.Spec : Prop :=
  ∀ n, (P4971033311330705684.a n : ℤ) = A325037 (n + 1)

end A325037

/-! ## A325037.P3175698701682737119

`lt[A318995(n+1)+A255201(n+1)/2, A003963(n+1)]+1`
-/

namespace A325037.P3175698701682737119
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318995 (n + 1) : ℚ) + (A255201 (n + 1) : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A325037.P3175698701682737119

namespace A325037

/-- `lt[A318995(n+1)+A255201(n+1)/2, A003963(n+1)]+1` -/
def P3175698701682737119.Spec : Prop :=
  ∀ n, (P3175698701682737119.a n : ℤ) = A325037 (n + 1)

end A325037

/-! ## A325037.P17413460442329755913

`∩[A379721(n+1), A000027(2*n+1)+1]/2`
-/

namespace A325037.P17413460442329755913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (2 * n + 1) + 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A325037.P17413460442329755913

namespace A325037

/-- `∩[A379721(n+1), A000027(2*n+1)+1]/2` -/
def P17413460442329755913.Spec : Prop :=
  ∀ n, P17413460442329755913.a n = (A325037 (n + 1) : ℚ)

end A325037

/-! ## A325037.P15719830737998704396

`A160413(∩[2*n, A379721(n+1)])`
-/

namespace A325037.P15719830737998704396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160413 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A325037.P15719830737998704396

namespace A325037

/-- `A160413(∩[2*n, A379721(n+1)])` -/
def P15719830737998704396.Spec : Prop :=
  ∀ n, P15719830737998704396.a n = A325037 (n + 1)

end A325037

/-!
# A325038: Heinz numbers of integer partitions whose sum of parts is greater than their product.

The programs for A325038, the canonical program `A325038.P16709005505528053204` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325038 has offset 1).

The definition of A325038 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A325044, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A325038.P16709005505528053204

`2*A325044(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A325038

/-- `2*A325044(n+1)` -/
def P16709005505528053204.Spec : Prop :=
  ∀ n, P16709005505528053204.a n = A325038 (n + 1)

theorem P16709005505528053204.correct : P16709005505528053204.Spec := by
  intro n
  simp only [A325038, Nat.add_sub_cancel]

end A325038

/-! ## A325038.P404638979939214203

`2*(comp[A325037(n+1)-1]+1)`
-/

namespace A325038.P404638979939214203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325037 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A325038.P404638979939214203

namespace A325038

/-- `2*(comp[A325037(n+1)-1]+1)` -/
def P404638979939214203.Spec : Prop :=
  ∀ n, (P404638979939214203.a n : ℤ) = A325038 (n + 1)

end A325038

/-! ## A325038.P4133509878416836954

`lt[A325036(1+n), 0]+1`
-/

namespace A325038.P4133509878416836954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A325038.P4133509878416836954

namespace A325038

/-- `lt[A325036(1+n), 0]+1` -/
def P4133509878416836954.Spec : Prop :=
  ∀ n, (P4133509878416836954.a n : ℤ) = A325038 (n + 1)

end A325038

/-! ## A325038.P5701401087665699277

`lt[A325036(n*a(gcd(2, n)-1)), 0]` with `a(0)=1`
-/

namespace A325038.P5701401087665699277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A325036 ((n : ℤ) * f1 (Nat.gcd 2 n - 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A325038.P5701401087665699277

namespace A325038

/-- `lt[A325036(n*a(gcd(2, n)-1)), 0]` -/
def P5701401087665699277.Spec : Prop :=
  ∀ n, (P5701401087665699277.a n : ℤ) = A325038 (n + 1)

end A325038

/-! ## A325038.P14574110378698476626

`A004277(A325044(n+1))`
-/

namespace A325038.P14574110378698476626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A325044 (n + 1)).toNat

end

end A325038.P14574110378698476626

namespace A325038

/-- `A004277(A325044(n+1))` -/
def P14574110378698476626.Spec : Prop :=
  ∀ n, P14574110378698476626.a n = A325038 (n + 1)

end A325038

/-! ## A325038.P6803976853535120318

`comp[A379721(n+1)-1]+1`
-/

namespace A325038.P6803976853535120318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A325038.P6803976853535120318

namespace A325038

/-- `comp[A379721(n+1)-1]+1` -/
def P6803976853535120318.Spec : Prop :=
  ∀ n, (P6803976853535120318.a n : ℤ) = A325038 (n + 1)

end A325038

/-! ## A325038.P8705557098535471872

`∩[A325044(n+1), A379722(n+1)]`
-/

namespace A325038.P8705557098535471872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325038.P8705557098535471872

namespace A325038

/-- `∩[A325044(n+1), A379722(n+1)]` -/
def P8705557098535471872.Spec : Prop :=
  ∀ n, (P8705557098535471872.a n : ℤ) = A325038 (n + 1)

end A325038

/-! ## A325038.P14711768840732227103

`lt[A325036(A028310(n)), 0]`
-/

namespace A325038.P14711768840732227103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A325038.P14711768840732227103

namespace A325038

/-- `lt[A325036(A028310(n)), 0]` -/
def P14711768840732227103.Spec : Prop :=
  ∀ n, (P14711768840732227103.a n : ℤ) = A325038 (n + 1)

end A325038

/-! ## A325038.P5048187355536644238

`A000267(A325044(n+1)²)`
-/

namespace A325038.P5048187355536644238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A325044 (n + 1) ^ 2).toNat

end

end A325038.P5048187355536644238

namespace A325038

/-- `A000267(A325044(n+1)²)` -/
def P5048187355536644238.Spec : Prop :=
  ∀ n, P5048187355536644238.a n = A325038 (n + 1)

end A325038

/-! ## A325038.P11465107045283573359

`A027434(A325044(n+1)²)`
-/

namespace A325038.P11465107045283573359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027434 (A325044 (n + 1) ^ 2).toNat

end

end A325038.P11465107045283573359

namespace A325038

/-- `A027434(A325044(n+1)²)` -/
def P11465107045283573359.Spec : Prop :=
  ∀ n, P11465107045283573359.a n = A325038 (n + 1)

end A325038

/-!
# A325040: Heinz numbers of integer partitions with the same product of parts as their conjugate.

The programs for A325040, the canonical program `A325040.P3131298566678064563` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325040 has offset 1).

The definition of A325040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325040.P3131298566678064563

`filter[A305801(n+1), A353570(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A325040

/-- `filter[A305801(n+1), A353570(#)]` -/
def P3131298566678064563.Spec : Prop :=
  ∀ n, P3131298566678064563.a n = A325040 (n + 1)

theorem P3131298566678064563.correct : P3131298566678064563.Spec := by
  intro n
  simp only [A325040, Nat.add_sub_cancel]

end A325040

/-! ## A325040.P17394453277362092546

`filter[A305890(n+1), A353570(#)]`
-/

namespace A325040.P17394453277362092546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P17394453277362092546

namespace A325040

/-- `filter[A305890(n+1), A353570(#)]` -/
def P17394453277362092546.Spec : Prop :=
  ∀ n, P17394453277362092546.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P17119948402271700777

`filter[A305900(n+1), A353570(#)]`
-/

namespace A325040.P17119948402271700777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P17119948402271700777

namespace A325040

/-- `filter[A305900(n+1), A353570(#)]` -/
def P17119948402271700777.Spec : Prop :=
  ∀ n, P17119948402271700777.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P11261239757707278186

`filter[A305901(n+1), A353570(#)]`
-/

namespace A325040.P11261239757707278186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P11261239757707278186

namespace A325040

/-- `filter[A305901(n+1), A353570(#)]` -/
def P11261239757707278186.Spec : Prop :=
  ∀ n, P11261239757707278186.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P6650324393995654322

`filter[A305903(n+1), A353570(#)]`
-/

namespace A325040.P6650324393995654322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P6650324393995654322

namespace A325040

/-- `filter[A305903(n+1), A353570(#)]` -/
def P6650324393995654322.Spec : Prop :=
  ∀ n, P6650324393995654322.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P10989553811887178749

`filter[A319704(n+1), A353570(#)]`
-/

namespace A325040.P10989553811887178749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P10989553811887178749

namespace A325040

/-- `filter[A319704(n+1), A353570(#)]` -/
def P10989553811887178749.Spec : Prop :=
  ∀ n, P10989553811887178749.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P12241717208440615508

`filter[A319707(n+1), A353570(#)]`
-/

namespace A325040.P12241717208440615508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P12241717208440615508

namespace A325040

/-- `filter[A319707(n+1), A353570(#)]` -/
def P12241717208440615508.Spec : Prop :=
  ∀ n, P12241717208440615508.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P6399906230671003

`filter[A331304(n+1), A353570(#)]`
-/

namespace A325040.P6399906230671003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P6399906230671003

namespace A325040

/-- `filter[A331304(n+1), A353570(#)]` -/
def P6399906230671003.Spec : Prop :=
  ∀ n, P6399906230671003.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P2223643299451339920

`filter[A379000(n+1), A353570(#)]`
-/

namespace A325040.P2223643299451339920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P2223643299451339920

namespace A325040

/-- `filter[A379000(n+1), A353570(#)]` -/
def P2223643299451339920.Spec : Prop :=
  ∀ n, P2223643299451339920.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P16348949560112000545

`filter[A324401(n+1), A353570(#)]`
-/

namespace A325040.P16348949560112000545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P16348949560112000545

namespace A325040

/-- `filter[A324401(n+1), A353570(#)]` -/
def P16348949560112000545.Spec : Prop :=
  ∀ n, P16348949560112000545.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P12457881051074160526

`filter[A305902(n+1), A353570(#)]`
-/

namespace A325040.P12457881051074160526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P12457881051074160526

namespace A325040

/-- `filter[A305902(n+1), A353570(#)]` -/
def P12457881051074160526.Spec : Prop :=
  ∀ n, P12457881051074160526.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P5972666934400360583

`eq[1, A353570(n+1)]+1`
-/

namespace A325040.P5972666934400360583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353570 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325040.P5972666934400360583

namespace A325040

/-- `eq[1, A353570(n+1)]+1` -/
def P5972666934400360583.Spec : Prop :=
  ∀ n, (P5972666934400360583.a n : ℤ) = A325040 (n + 1)

end A325040

/-! ## A325040.P13400311856358229001

`filter[A319701(n+1), A353570(#)]`
-/

namespace A325040.P13400311856358229001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P13400311856358229001

namespace A325040

/-- `filter[A319701(n+1), A353570(#)]` -/
def P13400311856358229001.Spec : Prop :=
  ∀ n, P13400311856358229001.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P7176977290707583141

`filter[A326203(n+1), A353570(#)]`
-/

namespace A325040.P7176977290707583141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P7176977290707583141

namespace A325040

/-- `filter[A326203(n+1), A353570(#)]` -/
def P7176977290707583141.Spec : Prop :=
  ∀ n, P7176977290707583141.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P4089013621851632265

`filter[A326202(n+1), A353570(#)]`
-/

namespace A325040.P4089013621851632265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P4089013621851632265

namespace A325040

/-- `filter[A326202(n+1), A353570(#)]` -/
def P4089013621851632265.Spec : Prop :=
  ∀ n, P4089013621851632265.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P7809603592057660031

`filter[A322810(n+1), A353570(#)]`
-/

namespace A325040.P7809603592057660031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P7809603592057660031

namespace A325040

/-- `filter[A322810(n+1), A353570(#)]` -/
def P7809603592057660031.Spec : Prop :=
  ∀ n, P7809603592057660031.a n = A325040 (n + 1)

end A325040

/-! ## A325040.P1740924139020515207

`filter[A326201(n+1), A353570(#)]`
-/

namespace A325040.P1740924139020515207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353570 (f1 j).toNat = 1) n)

end

end A325040.P1740924139020515207

namespace A325040

/-- `filter[A326201(n+1), A353570(#)]` -/
def P1740924139020515207.Spec : Prop :=
  ∀ n, P1740924139020515207.a n = A325040 (n + 1)

end A325040

/-!
# A325041: Heinz numbers of integer partitions whose product of parts is one greater than their sum.

The programs for A325041, there is no canonical definition to state claims against.
-/

/-! ## A325041.P8802797761731985689

`A301988(n+1)/dr(A037074(n+1)-6)`
-/

namespace A325041.P8802797761731985689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301988 (n + 1) : ℚ) / (SequenceMachineLib.digitalRoot (A037074 (n + 1) - 6) : ℚ)

end

end A325041.P8802797761731985689

/-! ## A325041.P12816900886051336864

`A301988(n+1)/A291363(A008574(n))`
-/

namespace A325041.P12816900886051336864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301988 (n + 1) : ℚ) / (A291363 (A008574 n).toNat : ℚ)

end

end A325041.P12816900886051336864

/-! ## A325041.P9865320270649694359

`A301988(n+1)/A291363(A103517(n))`
-/

namespace A325041.P9865320270649694359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301988 (n + 1) : ℚ) / (A291363 (A103517 n).toNat : ℚ)

end

end A325041.P9865320270649694359

/-! ## A325041.P11363580769658831174

`A301988(n+1)/A291363(A025487(n+1))`
-/

namespace A325041.P11363580769658831174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301988 (n + 1) : ℚ) / (A291363 (A025487 (n + 1)).toNat : ℚ)

end

end A325041.P11363580769658831174

/-! ## A325041.P8506163915349322434

`A301988(n+1)/A291363(A181821(n+1))`
-/

namespace A325041.P8506163915349322434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301988 (n + 1) : ℚ) / (A291363 (A181821 (n + 1)).toNat : ℚ)

end

end A325041.P8506163915349322434

/-!
# A325042: Heinz numbers of integer partitions whose product of parts is one fewer than their sum.

The programs for A325042, there is no canonical definition to state claims against.
-/

/-! ## A325042.P3944429222330971716

`2*A301987(n+1)`
-/

namespace A325042.P3944429222330971716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A301987 (n + 1)

end

end A325042.P3944429222330971716

/-! ## A325042.P18245823506319791161

`∪[A100484(n+1), A325043(n+1)]`
-/

namespace A325042.P18245823506319791161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325042.P18245823506319791161

/-! ## A325042.P5474465533334623959

`2*(lt[A325036(n+1)², 1]+1)`
-/

namespace A325042.P5474465533334623959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A325042.P5474465533334623959

/-! ## A325042.P8970374537974431431

`A004277(A301987(1+n))`
-/

namespace A325042.P8970374537974431431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A301987 (1 + n)).toNat

end

end A325042.P8970374537974431431

/-! ## A325042.P2508751977779375422

`A005843(A301987(n+1))`
-/

namespace A325042.P2508751977779375422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A301987 (n + 1)).toNat

end

end A325042.P2508751977779375422

/-! ## A325042.P6033855075060588981

`A004275(A301987(n+1)+1)`
-/

namespace A325042.P6033855075060588981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A301987 (n + 1) + 1).toNat

end

end A325042.P6033855075060588981

/-! ## A325042.P10245371233103828422

`A051755(A301987(n+1)+1)`
-/

namespace A325042.P10245371233103828422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051755 (A301987 (n + 1) + 1).toNat

end

end A325042.P10245371233103828422

/-! ## A325042.P12791416264119179767

`A092535(A301987(n+1)+1)`
-/

namespace A325042.P12791416264119179767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092535 (A301987 (n + 1) + 1).toNat

end

end A325042.P12791416264119179767

/-! ## A325042.P7478670554612620601

`A004271(A301987(n+1)+2)`
-/

namespace A325042.P7478670554612620601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004271 (A301987 (n + 1) + 2).toNat

end

end A325042.P7478670554612620601

/-! ## A325042.P15436090246532215854

`A004278(A301987(n+1)+2)`
-/

namespace A325042.P15436090246532215854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004278 (A301987 (n + 1) + 2).toNat

end

end A325042.P15436090246532215854

/-! ## A325042.P15175569921373156032

`A103517(A301987(n+1)-1)`
-/

namespace A325042.P15175569921373156032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (A301987 (n + 1) - 1).toNat

end

end A325042.P15175569921373156032

/-!
# A325043: Heinz numbers of integer partitions, with at least three parts, whose product of parts is one fewer than their sum.

The programs for A325043, there is no canonical definition to state claims against.
-/

/-! ## A325043.P977222135842305127

`2*A301988(n+1)`
-/

namespace A325043.P977222135842305127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A301988 (n + 1)

end

end A325043.P977222135842305127

/-! ## A325043.P3510937266230295361

`record[2*A301988(A152271(n))]`
-/

namespace A325043.P3510937266230295361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A301988 (A152271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325043.P3510937266230295361

/-! ## A325043.P447312288124757652

`A301988(n+1)+A301988(1+n)`
-/

namespace A325043.P447312288124757652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301988 (n + 1) + A301988 (1 + n)

end

end A325043.P447312288124757652

/-! ## A325043.P8661077495065094826

`filter[A325042(n+1), A355447(#)]`
-/

namespace A325043.P8661077495065094826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325042 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A325043.P8661077495065094826

/-! ## A325043.P17539495436588152842

`filter[A325042(n+1), A369048(#)]`
-/

namespace A325043.P17539495436588152842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325042 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369048 (f1 j).toNat = 1) n)

end

end A325043.P17539495436588152842

/-!
# A325044: Heinz numbers of integer partitions whose sum of parts is greater than or equal to their product.

The programs for A325044, the canonical program `A325044.P2085090878600642654` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325044 has offset 1).

The definition of A325044 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A325038, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A325044.P11577997386078807166

`A325038(n+1)/2`
-/

namespace A325044.P11577997386078807166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325038 (n + 1) : ℚ) / 2

end

end A325044.P11577997386078807166

namespace A325044

/-- `A325038(n+1)/2` -/
def P11577997386078807166.Spec : Prop :=
  ∀ n, P11577997386078807166.a n = (A325044 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11577997386078807166.correct : P11577997386078807166.Spec := by
  sequence_tactic Tactics.unfold_references [A325044] [A325044.P11577997386078807166.a, A325044.P2085090878600642654.f1, A325044.P2085090878600642654.f2, A325044.P2085090878600642654.a] [A325036, A325036.P14148753285896189603.a, A325038, A325038.P16709005505528053204.a, A003963, A003963.P6853423646423809573.a, A056239, A056239.P13287054745083951466.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A108951, A108951.P1294613322156543690.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a] {features := []}

end A325044

/-! ## A325044.P17269931480728870199

`∪[A301987(n+1), A325038(n+1)]`
-/

namespace A325044.P17269931480728870199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325044.P17269931480728870199

namespace A325044

/-- `∪[A301987(n+1), A325038(n+1)]` -/
def P17269931480728870199.Spec : Prop :=
  ∀ n, (P17269931480728870199.a n : ℤ) = A325044 (n + 1)

end A325044

/-! ## A325044.P2085090878600642654

`lt[A325036(1+n), 1]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A325044

/-- `lt[A325036(1+n), 1]+1` -/
def P2085090878600642654.Spec : Prop :=
  ∀ n, (P2085090878600642654.a n : ℤ) = A325044 (n + 1)

theorem P2085090878600642654.correct : P2085090878600642654.Spec := by
  intro n
  simp only [A325044, Nat.add_sub_cancel]

end A325044

/-! ## A325044.P5313245197228666621

`comp[A325037(1+n)-1]+1`
-/

namespace A325044.P5313245197228666621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325037 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A325044.P5313245197228666621

namespace A325044

/-- `comp[A325037(1+n)-1]+1` -/
def P5313245197228666621.Spec : Prop :=
  ∀ n, (P5313245197228666621.a n : ℤ) = A325044 (n + 1)

end A325044

/-! ## A325044.P15003881005039036081

`lt[A325036(n*a(gcd(2, n)-1)), 0]` with `a(0)=2, a(1)=2`
-/

namespace A325044.P15003881005039036081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  A325036 ((n : ℤ) * f1 (Nat.gcd 2 n - 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A325044.P15003881005039036081

namespace A325044

/-- `lt[A325036(n*a(gcd(2, n)-1)), 0]` -/
def P15003881005039036081.Spec : Prop :=
  ∀ n, (P15003881005039036081.a n : ℤ) = A325044 (n + 1)

end A325044

/-! ## A325044.P12459616643663812781

`lt[A325036(A004277(n)), 0]`
-/

namespace A325044.P12459616643663812781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (A004277 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A325044.P12459616643663812781

namespace A325044

/-- `lt[A325036(A004277(n)), 0]` -/
def P12459616643663812781.Spec : Prop :=
  ∀ n, (P12459616643663812781.a n : ℤ) = A325044 (n + 1)

end A325044

/-! ## A325044.P12882822273736206788

`lt[A325036(A028310(n)), 1]`
-/

namespace A325044.P12882822273736206788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A325044.P12882822273736206788

namespace A325044

/-- `lt[A325036(A028310(n)), 1]` -/
def P12882822273736206788.Spec : Prop :=
  ∀ n, (P12882822273736206788.a n : ℤ) = A325044 (n + 1)

end A325044

/-! ## A325044.P8651202324655862970

`A020725(lt[A325036(n+1), 1])`
-/

namespace A325044.P8651202324655862970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A325044.P8651202324655862970

namespace A325044

/-- `A020725(lt[A325036(n+1), 1])` -/
def P8651202324655862970.Spec : Prop :=
  ∀ n, P8651202324655862970.a n = A325044 (n + 1)

end A325044

/-! ## A325044.P15688628531163206571

`(comp[A379721(n+1)-1]+1)/2`
-/

namespace A325044.P15688628531163206571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (n + 1) - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 : ℚ) / 2

end

end A325044.P15688628531163206571

namespace A325044

/-- `(comp[A379721(n+1)-1]+1)/2` -/
def P15688628531163206571.Spec : Prop :=
  ∀ n, P15688628531163206571.a n = (A325044 (n + 1) : ℚ)

end A325044

/-! ## A325044.P6101865448055335783

`A001281(A325038(n+1))`
-/

namespace A325044.P6101865448055335783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A325038 (n + 1)).toNat

end

end A325044.P6101865448055335783

namespace A325044

/-- `A001281(A325038(n+1))` -/
def P6101865448055335783.Spec : Prop :=
  ∀ n, P6101865448055335783.a n = A325044 (n + 1)

end A325044

/-!
# A325045: Number of factorizations of n whose conjugate as an integer partition has no ones.

The programs for A325045, there is no canonical definition to state claims against.
-/

/-! ## A325045.P8398621017814179994

`A293234(A033286(n+1))-A056170(A253560(n+1))`
-/

namespace A325045.P8398621017814179994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293234 (A033286 (n + 1)).toNat - A056170 (A253560 (n + 1)).toNat

end

end A325045.P8398621017814179994

/-! ## A325045.P5988214092139256931

`C(A376657(n+1), A318651(A122111(n+1)))`
-/

namespace A325045.P5988214092139256931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A376657 (n + 1)).toNat (A318651 (A122111 (n + 1)).toNat).toNat

end

end A325045.P5988214092139256931

/-! ## A325045.P14717084076154852870

`∏{p}[A238745(A181821(n+1)), A352514(#)]`
-/

namespace A325045.P14717084076154852870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238745 (A181821 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A352514 p

end

end A325045.P14717084076154852870

/-! ## A325045.P13980165757613973951

`A355741(A122111(n+1)+A006093(2*(n+1)))`
-/

namespace A325045.P13980165757613973951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355741 (A122111 (n + 1) + A006093 (2 * (n + 1))).toNat

end

end A325045.P13980165757613973951

/-! ## A325045.P16792584355801363098

`and(A376657(n+1), A379683(n))`
-/

namespace A325045.P16792584355801363098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A376657 (n + 1)) (A379683 n)

end

end A325045.P16792584355801363098

/-!
# A325046: G.f.: Sum_{n>=0} x^n * (1 + x^n)^n / (1 - x^(n+1))^(n+1).

The programs for A325046, there is no canonical definition to state claims against.
-/

/-! ## A325046.P648803179817559990

`A018302(A046854(n)+A002113(n+1))`
-/

namespace A325046.P648803179817559990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018302 (A046854 n + A002113 (n + 1)).toNat

end

end A325046.P648803179817559990

/-!
# A325047: Odd coefficients in Sum_{n>=0} x^n * (1 + x^n)^n / (1 - x^(n+1))^(n+1).

The programs for A325047, there is no canonical definition to state claims against.
-/

/-! ## A325047.P15866324102786327548

`A325046(n*(n+1))`
-/

namespace A325047.P15866324102786327548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325046 (n * (n + 1))

end

end A325047.P15866324102786327548

/-! ## A325047.P13091359000072452317

`record[A005369(n)*A325046(n)]`
-/

namespace A325047.P13091359000072452317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 n * A325046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325047.P13091359000072452317

/-! ## A325047.P2703492573293996910

`filter[A325046(n), A356172(#)]`
-/

namespace A325047.P2703492573293996910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356172 (f1 j).toNat = 1) n)

end

end A325047.P2703492573293996910

/-! ## A325047.P4341398627132313918

`filter[A325046(n), A374134(#)]`
-/

namespace A325047.P4341398627132313918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A325047.P4341398627132313918

/-!
# A325050: a(n) = Product_{k=0..n} (k!^2 + 1).

The programs for A325050, there is no canonical definition to state claims against.
-/

/-! ## A325050.P8060649535334532215

`∏[1+n!²]`
-/

namespace A325050.P8060649535334532215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.factorial n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A325050.P8060649535334532215

/-! ## A325050.P10736297548770524360

`∏[n!^2+1]`
-/

namespace A325050.P10736297548770524360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A325050.P10736297548770524360

/-! ## A325050.P8184230218438844970

`∏[or(2, n!²)-1]`
-/

namespace A325050.P8184230218438844970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (Nat.factorial n ^ 2) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A325050.P8184230218438844970

/-! ## A325050.P8999897551233475256

`∏[xor(2, n!²)-1]`
-/

namespace A325050.P8999897551233475256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (Nat.factorial n ^ 2) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A325050.P8999897551233475256

/-! ## A325050.P17848097544402712024

`∏[n!*n!+1]`
-/

namespace A325050.P17848097544402712024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.factorial n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A325050.P17848097544402712024

/-!
# A325054: Sum of all compositions [c_1, c_2, ..., c_q] of n encoded as Product_{i=1..q} prime(i)^(c_i).

The programs for A325054, there is no canonical definition to state claims against.
-/

/-! ## A325054.P12692866366642829942

`A340288((n+1)^n+1)`
-/

namespace A325054.P12692866366642829942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340288 ((n + 1) ^ n + 1)

end

end A325054.P12692866366642829942

/-!
# A325056: Index of n-th low point in A076042.

The programs for A325056, there is no canonical definition to state claims against.
-/

/-! ## A325056.P6010573924521233437

`∑[A324792(n)]-A324792(n)`
-/

namespace A325056.P6010573924521233437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A324792 n

end

end A325056.P6010573924521233437

/-! ## A325056.P3868363770950592349

`lt[A076042(n), A168277(n+1)]`
-/

namespace A325056.P3868363770950592349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168277 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325056.P3868363770950592349

/-! ## A325056.P9229256526258032348

`lt[A076042(n), A189887(n+1)]`
-/

namespace A325056.P9229256526258032348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189887 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325056.P9229256526258032348

/-! ## A325056.P13974547063474084260

`∑[A279891(A229354(n))-1]-(A279891(A229354(n))-1)`
-/

namespace A325056.P13974547063474084260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279891 (A229354 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A279891 (A229354 n).toNat - 1)

end

end A325056.P13974547063474084260

/-! ## A325056.P18251648439689246377

`∑[A131507(A171761(n))+4]-(A131507(A171761(n))+4)`
-/

namespace A325056.P18251648439689246377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 (A171761 n).toNat + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A131507 (A171761 n).toNat + 4)

end

end A325056.P18251648439689246377

/-!
# A325057: Number of positive integers k <= prime(n)# so that (k mod p_1) < (k mod p_2) < ... < (k mod p_n).

The programs for A325057, there is no canonical definition to state claims against.
-/

/-! ## A325057.P13546850266346659501

`A347205(A320877(n))`
-/

namespace A325057.P13546850266346659501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347205 (A320877 n).toNat

end

end A325057.P13546850266346659501

/-!
# A325058: Starts of runs of 7 consecutive exponentially odd numbers (A268335).

The programs for A325058, there is no canonical definition to state claims against.
-/

/-! ## A325058.P14018969385946224148

`A000010(A090784(n+1)^A090751(n+2)²)+5`
-/

namespace A325058.P14018969385946224148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (SequenceMachineLib.roundAway ((A090784 (n + 1) : ℚ) ^ (A090751 (n + 2) ^ 2 : ℤ))).toNat + 5

end

end A325058.P14018969385946224148

/-!
# A325059: G.f.: Sum_{n>=0} x^n * (1 + (1+x)^n)^n / (1 - x*(1+x)^n)^(n+1).

The programs for A325059, there is no canonical definition to state claims against.
-/

/-! ## A325059.P17726264130560311065

`A008620(Δ[Δ[A006790(n)]])`
-/

namespace A325059.P17726264130560311065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006790 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (f1 (n + 1) - f1 n).toNat

end

end A325059.P17726264130560311065

/-!
# A325060: E.g.f. A(x) satisfies: A(x) = Sum_{n>=0} x^n * exp(n^2*x) / A(x)^n.

The programs for A325060, there is no canonical definition to state claims against.
-/

/-! ## A325060.P1926081678758329869

`A210436(A192804(n)*A218672(n))`
-/

namespace A325060.P1926081678758329869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210436 (A192804 n * A218672 n).toNat

end

end A325060.P1926081678758329869

/-!
# A325061: E.g.f. A(x) satisfies: x = Sum_{n>=1} x^n * exp(n^2*x) / A(x)^n.

The programs for A325061, there is no canonical definition to state claims against.
-/

/-! ## A325061.P5528107776326489959

`∩[A023862(n+1), A133231(n)]`
-/

namespace A325061.P5528107776326489959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133231 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325061.P5528107776326489959

/-!
# A325067: Prime numbers congruent to 1 modulo 16 representable by both x^2 + 32*y^2 and x^2 + 64*y^2.

The programs for A325067, there is no canonical definition to state claims against.
-/

/-! ## A325067.P559389026093762459

`∩[A014754(n+1), A094407(n+1)]`
-/

namespace A325067.P559389026093762459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P559389026093762459

/-! ## A325067.P13466101489107713339

`∩[A014754(n+1), A105389(n+1)]`
-/

namespace A325067.P13466101489107713339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P13466101489107713339

/-! ## A325067.P6068417278828057756

`∩[A094407(n+1), A105389(n+1)]`
-/

namespace A325067.P6068417278828057756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P6068417278828057756

/-! ## A325067.P18414144532572188878

`∩[A040098(n+1), A094407(n+1)]`
-/

namespace A325067.P18414144532572188878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P18414144532572188878

/-! ## A325067.P9444878721039344507

`∩[A040098(n+1), A105389(n+1)]`
-/

namespace A325067.P9444878721039344507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P9444878721039344507

/-! ## A325067.P6754249595851560124

`∩[A051071(n+1), A094407(n+1)]`
-/

namespace A325067.P6754249595851560124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P6754249595851560124

/-! ## A325067.P11220320673511047999

`∩[A051071(n+1), A105389(n+1)]`
-/

namespace A325067.P11220320673511047999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P11220320673511047999

/-! ## A325067.P8485714885512462865

`∩[A014754(n+1), A214588(n+1)]`
-/

namespace A325067.P8485714885512462865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P8485714885512462865

/-! ## A325067.P7994565241047988458

`∩[A105389(n+1), A214588(n+1)]`
-/

namespace A325067.P7994565241047988458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P7994565241047988458

/-! ## A325067.P3091992600736578269

`∩[A014754(n+1), A158057(n)]`
-/

namespace A325067.P3091992600736578269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P3091992600736578269

/-! ## A325067.P8116229456569621370

`∩[A040098(n+1), A158057(n)]`
-/

namespace A325067.P8116229456569621370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P8116229456569621370

/-! ## A325067.P5914506333791457652

`∩[A051071(n+1), A158057(n)]`
-/

namespace A325067.P5914506333791457652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P5914506333791457652

/-! ## A325067.P11588836046277060801

`∩[A105389(n+1), A158057(n)]`
-/

namespace A325067.P11588836046277060801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P11588836046277060801

/-! ## A325067.P12974694277911468277

`∩[A014754(n+1), A319281(n+1)]`
-/

namespace A325067.P12974694277911468277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P12974694277911468277

/-! ## A325067.P13178340848849511667

`∩[A040098(n+1), A319281(n+1)]`
-/

namespace A325067.P13178340848849511667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P13178340848849511667

/-! ## A325067.P6594249361785614629

`∩[A051071(n+1), A319281(n+1)]`
-/

namespace A325067.P6594249361785614629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P6594249361785614629

/-! ## A325067.P6821675530283253414

`∩[A105389(n+1), A319281(n+1)]`
-/

namespace A325067.P6821675530283253414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P6821675530283253414

/-! ## A325067.P234912780286692169

`∩[A014754(n+1), A151977(n+1)]`
-/

namespace A325067.P234912780286692169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P234912780286692169

/-! ## A325067.P951055667677833690

`∩[A040098(n+1), A151977(n+1)]`
-/

namespace A325067.P951055667677833690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P951055667677833690

/-! ## A325067.P4056655575044402133

`∩[A051071(n+1), A151977(n+1)]`
-/

namespace A325067.P4056655575044402133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325067.P4056655575044402133

/-!
# A325068: Prime numbers congruent to 1 modulo 16 representable neither by x^2 + 32*y^2 nor by x^2 + 64*y^2.

The programs for A325068, there is no canonical definition to state claims against.
-/

/-! ## A325068.P12146654759493929207

`∩[A121243(n+1), A400743(n+1)]`
-/

namespace A325068.P12146654759493929207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P12146654759493929207

/-! ## A325068.P15423197982490440072

`∩[A094407(n+1), A121243(n+1)]`
-/

namespace A325068.P15423197982490440072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P15423197982490440072

/-! ## A325068.P5949479420922019092

`∩[A094407(n+1), A293394(n+1)]`
-/

namespace A325068.P5949479420922019092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P5949479420922019092

/-! ## A325068.P1696338110611138647

`∩[A121243(n+1), A293394(n+1)]`
-/

namespace A325068.P1696338110611138647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P1696338110611138647

/-! ## A325068.P5708212947286636820

`∩[A293394(n+1), A400743(n+1)]`
-/

namespace A325068.P5708212947286636820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P5708212947286636820

/-! ## A325068.P4792238862733199749

`∩[A121243(n+1), A392947(n+1)]`
-/

namespace A325068.P4792238862733199749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P4792238862733199749

/-! ## A325068.P3164895918862741476

`∩[A293394(n+1), A309581(n+1)]`
-/

namespace A325068.P3164895918862741476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P3164895918862741476

/-! ## A325068.P8626962461090129405

`∩[A121243(n+1), A214588(n+1)]`
-/

namespace A325068.P8626962461090129405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P8626962461090129405

/-! ## A325068.P1235470319332189944

`∩[A214588(n+1), A293394(n+1)]`
-/

namespace A325068.P1235470319332189944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P1235470319332189944

/-! ## A325068.P14511493766192826770

`∩[A070179(n+1), A094407(n+1)]`
-/

namespace A325068.P14511493766192826770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P14511493766192826770

/-! ## A325068.P255492499429468022

`∩[A070179(n+1), A121243(n+1)]`
-/

namespace A325068.P255492499429468022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P255492499429468022

/-! ## A325068.P18052266936504772549

`∩[A070179(n+1), A214588(n+1)]`
-/

namespace A325068.P18052266936504772549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P18052266936504772549

/-! ## A325068.P14446602959680238312

`∩[A070179(n+1), A309581(n+1)]`
-/

namespace A325068.P14446602959680238312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P14446602959680238312

/-! ## A325068.P17832345280909111431

`∩[A070179(n+1), A400743(n+1)]`
-/

namespace A325068.P17832345280909111431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P17832345280909111431

/-! ## A325068.P13331411096308020471

`∩[A040100(n+1), A094407(n+1)]`
-/

namespace A325068.P13331411096308020471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P13331411096308020471

/-! ## A325068.P4699019207504705204

`∩[A040100(n+1), A121243(n+1)]`
-/

namespace A325068.P4699019207504705204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P4699019207504705204

/-! ## A325068.P8270107955994450605

`∩[A094407(n+1), A216690(n+1)]`
-/

namespace A325068.P8270107955994450605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P8270107955994450605

/-! ## A325068.P2486387488826795396

`∩[A121243(n+1), A216690(n+1)]`
-/

namespace A325068.P2486387488826795396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P2486387488826795396

/-! ## A325068.P6144670954829379815

`∩[A040100(n+1), A400743(n+1)]`
-/

namespace A325068.P6144670954829379815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P6144670954829379815

/-! ## A325068.P11716418266716979529

`∩[A216690(n+1), A309581(n+1)]`
-/

namespace A325068.P11716418266716979529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325068.P11716418266716979529

/-!
# A325069: Prime numbers congruent to 9 modulo 16 representable by x^2 + 32*y^2.

The programs for A325069, there is no canonical definition to state claims against.
-/

/-! ## A325069.P1787159851870888531

`∩[A105126(n+1), A293394(n+1)]`
-/

namespace A325069.P1787159851870888531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P1787159851870888531

/-! ## A325069.P13281303247697712357

`∩[A105126(n+1), A105389(n+1)]`
-/

namespace A325069.P13281303247697712357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P13281303247697712357

/-! ## A325069.P986106095643201640

`∩[A105389(n+1), A293394(n+1)]`
-/

namespace A325069.P986106095643201640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P986106095643201640

/-! ## A325069.P8489830876303617584

`∩[A105126(n+1), A385224(n+1)]`
-/

namespace A325069.P8489830876303617584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385224 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P8489830876303617584

/-! ## A325069.P6501091271030345065

`∩[A293394(n+1), A385224(n+1)]`
-/

namespace A325069.P6501091271030345065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385224 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P6501091271030345065

/-! ## A325069.P10629062617162528416

`∩[A105126(n+1), A392947(n+1)]`
-/

namespace A325069.P10629062617162528416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P10629062617162528416

/-! ## A325069.P16301555632083856957

`∩[A070179(n+1), A105126(n+1)]`
-/

namespace A325069.P16301555632083856957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P16301555632083856957

/-! ## A325069.P9457679518870559849

`∩[A070179(n+1), A105389(n+1)]`
-/

namespace A325069.P9457679518870559849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P9457679518870559849

/-! ## A325069.P616805219187077267

`∩[A070179(n+1), A385224(n+1)]`
-/

namespace A325069.P616805219187077267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385224 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P616805219187077267

/-! ## A325069.P8080351208963349842

`∩[A040100(n+1), A105126(n+1)]`
-/

namespace A325069.P8080351208963349842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P8080351208963349842

/-! ## A325069.P17814080251965256732

`∩[A040100(n+1), A105389(n+1)]`
-/

namespace A325069.P17814080251965256732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P17814080251965256732

/-! ## A325069.P80324463945946623

`∩[A105126(n+1), A216690(n+1)]`
-/

namespace A325069.P80324463945946623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P80324463945946623

/-! ## A325069.P15987799402862815414

`∩[A105389(n+1), A216690(n+1)]`
-/

namespace A325069.P15987799402862815414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P15987799402862815414

/-! ## A325069.P13155679529957789177

`∩[A070179(n+1), A296368(n)]`
-/

namespace A325069.P13155679529957789177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296368 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P13155679529957789177

/-! ## A325069.P5083127973852446158

`∩[A105389(n+1), A296368(n)]`
-/

namespace A325069.P5083127973852446158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296368 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P5083127973852446158

/-! ## A325069.P4929109003923078881

`∩[A296368(n), A385224(n+1)]`
-/

namespace A325069.P4929109003923078881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296368 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385224 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P4929109003923078881

/-! ## A325069.P9264657362180984492

`∩[A296368(n), A392947(n+1)]`
-/

namespace A325069.P9264657362180984492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296368 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P9264657362180984492

/-! ## A325069.P10458882630863230095

`∩[A070179(n+1), A214865(n+1)]`
-/

namespace A325069.P10458882630863230095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P10458882630863230095

/-! ## A325069.P16508115288099323425

`∩[A105389(n+1), A214865(n+1)]`
-/

namespace A325069.P16508115288099323425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P16508115288099323425

/-! ## A325069.P16653212634837326917

`∩[A214865(n+1), A293394(n+1)]`
-/

namespace A325069.P16653212634837326917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325069.P16653212634837326917

/-!
# A325070: Prime numbers congruent to 9 modulo 16 representable by x^2 + 64*y^2.

The programs for A325070, there is no canonical definition to state claims against.
-/

/-! ## A325070.P6332977321157582221

`∩[A014754(n+1), A121243(n+1)]`
-/

namespace A325070.P6332977321157582221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P6332977321157582221

/-! ## A325070.P12931076991892062357

`∩[A014754(n+1), A105126(n+1)]`
-/

namespace A325070.P12931076991892062357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P12931076991892062357

/-! ## A325070.P12256469465246706150

`∩[A105126(n+1), A121243(n+1)]`
-/

namespace A325070.P12256469465246706150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P12256469465246706150

/-! ## A325070.P12797318951232767129

`∩[A040098(n+1), A105126(n+1)]`
-/

namespace A325070.P12797318951232767129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P12797318951232767129

/-! ## A325070.P18018542922761612044

`∩[A040098(n+1), A121243(n+1)]`
-/

namespace A325070.P18018542922761612044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P18018542922761612044

/-! ## A325070.P2145015878028741316

`∩[A051071(n+1), A105126(n+1)]`
-/

namespace A325070.P2145015878028741316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P2145015878028741316

/-! ## A325070.P6236956984607516787

`∩[A051071(n+1), A121243(n+1)]`
-/

namespace A325070.P6236956984607516787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P6236956984607516787

/-! ## A325070.P11965027464735995265

`∩[A105126(n+1), A309581(n+1)]`
-/

namespace A325070.P11965027464735995265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P11965027464735995265

/-! ## A325070.P8537459883417146784

`∩[A105126(n+1), A385221(n+1)]`
-/

namespace A325070.P8537459883417146784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P8537459883417146784

/-! ## A325070.P3438333054012224043

`∩[A121243(n+1), A385221(n+1)]`
-/

namespace A325070.P3438333054012224043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P3438333054012224043

/-! ## A325070.P8611973345853550727

`∩[A014754(n+1), A296368(n)]`
-/

namespace A325070.P8611973345853550727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296368 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P8611973345853550727

/-! ## A325070.P9094295209304579660

`∩[A121243(n+1), A296368(n)]`
-/

namespace A325070.P9094295209304579660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296368 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P9094295209304579660

/-! ## A325070.P6516500151050164941

`∩[A014754(n+1), A214865(n+1)]`
-/

namespace A325070.P6516500151050164941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P6516500151050164941

/-! ## A325070.P6482100217990898394

`∩[A121243(n+1), A214865(n+1)]`
-/

namespace A325070.P6482100217990898394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P6482100217990898394

/-! ## A325070.P10161179117783155218

`∩[A014754(n+1), A049638(n)]`
-/

namespace A325070.P10161179117783155218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049638 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P10161179117783155218

/-! ## A325070.P14948445897496662512

`∩[A014754(n+1), A273834(n)]`
-/

namespace A325070.P14948445897496662512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273834 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P14948445897496662512

/-! ## A325070.P8068196819856511426

`∩[A014754(n+1), A273420(n)]`
-/

namespace A325070.P8068196819856511426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325070.P8068196819856511426

/-!
# A325071: Prime numbers congruent to 1 modulo 20 representable by both x^2 + 20*y^2 and x^2 + 100*y^2.

The programs for A325071, there is no canonical definition to state claims against.
-/

/-! ## A325071.P17727611723660806289

`∩[A030430(n+1), A047650(n)]`
-/

namespace A325071.P17727611723660806289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P17727611723660806289

/-! ## A325071.P17835253065328714515

`filter[A107219(n+1), #%10]`
-/

namespace A325071.P17835253065328714515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 10 = 1) n)

end

end A325071.P17835253065328714515

/-! ## A325071.P9716520133469507767

`∩[A047650(n), A107219(n+1)]`
-/

namespace A325071.P9716520133469507767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P9716520133469507767

/-! ## A325071.P8427707705992626456

`∩[A030430(n+1), A107219(n+1)]`
-/

namespace A325071.P8427707705992626456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P8427707705992626456

/-! ## A325071.P1233898048775599221

`∩[A047650(n), A141881(n+1)]`
-/

namespace A325071.P1233898048775599221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P1233898048775599221

/-! ## A325071.P14165140310704570671

`∩[A107219(n+1), A141881(n+1)]`
-/

namespace A325071.P14165140310704570671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P14165140310704570671

/-! ## A325071.P16777423552576112361

`∩[A047650(n), A179446(n+1)]`
-/

namespace A325071.P16777423552576112361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P16777423552576112361

/-! ## A325071.P3881671031197594692

`∩[A107219(n+1), A179446(n+1)]`
-/

namespace A325071.P3881671031197594692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P3881671031197594692

/-! ## A325071.P12997759073180144673

`∩[A045453(n+1), A047650(n)]`
-/

namespace A325071.P12997759073180144673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P12997759073180144673

/-! ## A325071.P8335135209932357019

`∩[A045453(n+1), A107219(n+1)]`
-/

namespace A325071.P8335135209932357019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P8335135209932357019

/-! ## A325071.P12064613467564783216

`∩[A047650(n), A090756(n+1)]`
-/

namespace A325071.P12064613467564783216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P12064613467564783216

/-! ## A325071.P16313283961431476212

`∩[A090756(n+1), A107219(n+1)]`
-/

namespace A325071.P16313283961431476212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P16313283961431476212

/-! ## A325071.P904930394163146947

`∩[A047650(n), A327752(n+1)]`
-/

namespace A325071.P904930394163146947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P904930394163146947

/-! ## A325071.P11205533069261680215

`∩[A107219(n+1), A327752(n+1)]`
-/

namespace A325071.P11205533069261680215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P11205533069261680215

/-! ## A325071.P2008419138984428018

`∩[A004615(n+1), A047650(n)]`
-/

namespace A325071.P2008419138984428018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P2008419138984428018

/-! ## A325071.P9686228488297015067

`∩[A004615(n+1), A107219(n+1)]`
-/

namespace A325071.P9686228488297015067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P9686228488297015067

/-! ## A325071.P14141396537756428282

`∩[A040105(n+1), A047650(n)]`
-/

namespace A325071.P14141396537756428282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P14141396537756428282

/-! ## A325071.P9382876736679072072

`∩[A040105(n+1), A141881(n+1)]`
-/

namespace A325071.P9382876736679072072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P9382876736679072072

/-! ## A325071.P14601385501324139595

`∩[A045407(n+1), A047650(n)]`
-/

namespace A325071.P14601385501324139595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P14601385501324139595

/-! ## A325071.P10954978211967658221

`∩[A045429(n+1), A047650(n)]`
-/

namespace A325071.P10954978211967658221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045429 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325071.P10954978211967658221

/-!
# A325072: Prime numbers congruent to 1 modulo 20 neither representable by x^2 + 20*y^2 nor by x^2 + 100*y^2.

The programs for A325072, there is no canonical definition to state claims against.
-/

/-! ## A325072.P7061247648975119439

`∩[A030430(n+1), A106963(n+1)]`
-/

namespace A325072.P7061247648975119439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P7061247648975119439

/-! ## A325072.P15552537318304686579

`∩[A106963(n+1), A141881(n+1)]`
-/

namespace A325072.P15552537318304686579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P15552537318304686579

/-! ## A325072.P9972212270918859191

`filter[A107218(n+1), #%10]`
-/

namespace A325072.P9972212270918859191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 10 = 1) n)

end

end A325072.P9972212270918859191

/-! ## A325072.P12330127863846283337

`∩[A030430(n+1), A107218(n+1)]`
-/

namespace A325072.P12330127863846283337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P12330127863846283337

/-! ## A325072.P6073179569696082698

`∩[A106963(n+1), A107218(n+1)]`
-/

namespace A325072.P6073179569696082698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P6073179569696082698

/-! ## A325072.P3589470687285988515

`∩[A107218(n+1), A141881(n+1)]`
-/

namespace A325072.P3589470687285988515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P3589470687285988515

/-! ## A325072.P1348354374820754297

`∩[A106963(n+1), A179446(n+1)]`
-/

namespace A325072.P1348354374820754297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P1348354374820754297

/-! ## A325072.P13159932603120722693

`∩[A107218(n+1), A179446(n+1)]`
-/

namespace A325072.P13159932603120722693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P13159932603120722693

/-! ## A325072.P1832429889634553634

`∩[A045453(n+1), A107218(n+1)]`
-/

namespace A325072.P1832429889634553634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P1832429889634553634

/-! ## A325072.P4016163921235930347

`∩[A090756(n+1), A106963(n+1)]`
-/

namespace A325072.P4016163921235930347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P4016163921235930347

/-! ## A325072.P9698815085230230447

`∩[A090756(n+1), A107218(n+1)]`
-/

namespace A325072.P9698815085230230447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P9698815085230230447

/-! ## A325072.P13982009587850902171

`∩[A106963(n+1), A327752(n+1)]`
-/

namespace A325072.P13982009587850902171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P13982009587850902171

/-! ## A325072.P1089487804840553485

`∩[A107218(n+1), A327752(n+1)]`
-/

namespace A325072.P1089487804840553485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P1089487804840553485

/-! ## A325072.P18259872804956312694

`∩[A004615(n+1), A106963(n+1)]`
-/

namespace A325072.P18259872804956312694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P18259872804956312694

/-! ## A325072.P7161166781656200032

`∩[A004615(n+1), A107218(n+1)]`
-/

namespace A325072.P7161166781656200032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P7161166781656200032

/-! ## A325072.P17544116140275293509

`∩[A045429(n+1), A106963(n+1)]`
-/

namespace A325072.P17544116140275293509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045429 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P17544116140275293509

/-! ## A325072.P16376412126755652422

`∩[A045407(n+1), A107218(n+1)]`
-/

namespace A325072.P16376412126755652422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P16376412126755652422

/-! ## A325072.P4138323675850913201

`∩[A045429(n+1), A107218(n+1)]`
-/

namespace A325072.P4138323675850913201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045429 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P4138323675850913201

/-! ## A325072.P10785051615052875129

`∩[A045372(n+1), A106963(n+1)]`
-/

namespace A325072.P10785051615052875129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P10785051615052875129

/-! ## A325072.P15536036394846061009

`∩[A045349(n+1), A107218(n+1)]`
-/

namespace A325072.P15536036394846061009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325072.P15536036394846061009

/-!
# A325073: Prime numbers congruent to 9 modulo 20 representable by x^2 + 20*y^2.

The programs for A325073, there is no canonical definition to state claims against.
-/

/-! ## A325073.P4013226604408738405

`∩[A030433(n+1), A047650(n)]`
-/

namespace A325073.P4013226604408738405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P4013226604408738405

/-! ## A325073.P2935251340540844700

`∩[A047650(n), A141883(n+1)]`
-/

namespace A325073.P2935251340540844700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P2935251340540844700

/-! ## A325073.P5485797991331936746

`∩[A047650(n), A107218(n+1)]`
-/

namespace A325073.P5485797991331936746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P5485797991331936746

/-! ## A325073.P5054755953569313513

`∩[A030433(n+1), A107218(n+1)]`
-/

namespace A325073.P5054755953569313513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P5054755953569313513

/-! ## A325073.P9311877394068657380

`∩[A107218(n+1), A141883(n+1)]`
-/

namespace A325073.P9311877394068657380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P9311877394068657380

/-! ## A325073.P14104382878712615567

`∩[A045457(n+1), A047650(n)]`
-/

namespace A325073.P14104382878712615567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P14104382878712615567

/-! ## A325073.P17121135024342373480

`∩[A045457(n+1), A107218(n+1)]`
-/

namespace A325073.P17121135024342373480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P17121135024342373480

/-! ## A325073.P13727902623764279701

`∩[A047650(n), A327753(n+1)]`
-/

namespace A325073.P13727902623764279701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P13727902623764279701

/-! ## A325073.P8732819728081270912

`∩[A107218(n+1), A327753(n+1)]`
-/

namespace A325073.P8732819728081270912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P8732819728081270912

/-! ## A325073.P10204682211892911018

`∩[A004618(n+1), A047650(n)]`
-/

namespace A325073.P10204682211892911018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P10204682211892911018

/-! ## A325073.P1324240204560515944

`∩[A004618(n+1), A107218(n+1)]`
-/

namespace A325073.P1324240204560515944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P1324240204560515944

/-! ## A325073.P8841541574453877262

`∩[A045413(n+1), A047650(n)]`
-/

namespace A325073.P8841541574453877262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P8841541574453877262

/-! ## A325073.P2773496386485259712

`∩[A045435(n+1), A047650(n)]`
-/

namespace A325073.P2773496386485259712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P2773496386485259712

/-! ## A325073.P11504139059020811656

`∩[A045413(n+1), A107218(n+1)]`
-/

namespace A325073.P11504139059020811656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P11504139059020811656

/-! ## A325073.P1131726130568682351

`∩[A045435(n+1), A107218(n+1)]`
-/

namespace A325073.P1131726130568682351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P1131726130568682351

/-! ## A325073.P12266113435882556203

`∩[A045356(n+1), A047650(n)]`
-/

namespace A325073.P12266113435882556203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P12266113435882556203

/-! ## A325073.P8329172060960416703

`∩[A045378(n+1), A047650(n)]`
-/

namespace A325073.P8329172060960416703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P8329172060960416703

/-! ## A325073.P16688071552350072828

`∩[A045356(n+1), A107218(n+1)]`
-/

namespace A325073.P16688071552350072828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P16688071552350072828

/-! ## A325073.P5059113092557709356

`∩[A045378(n+1), A107218(n+1)]`
-/

namespace A325073.P5059113092557709356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P5059113092557709356

/-! ## A325073.P6949386971346155551

`∩[A040106(n+1), A047650(n)]`
-/

namespace A325073.P6949386971346155551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325073.P6949386971346155551

/-!
# A325074: Prime numbers congruent to 9 modulo 20 representable by x^2 + 100*y^2.

The programs for A325074, there is no canonical definition to state claims against.
-/

/-! ## A325074.P480825634484207194

`∩[A030433(n+1), A107219(n+1)]`
-/

namespace A325074.P480825634484207194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P480825634484207194

/-! ## A325074.P1385918873443129099

`∩[A107219(n+1), A141883(n+1)]`
-/

namespace A325074.P1385918873443129099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P1385918873443129099

/-! ## A325074.P779141527408925256

`∩[A030433(n+1), A106963(n+1)]`
-/

namespace A325074.P779141527408925256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P779141527408925256

/-! ## A325074.P6901808344138151133

`∩[A106963(n+1), A107219(n+1)]`
-/

namespace A325074.P6901808344138151133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P6901808344138151133

/-! ## A325074.P14696457151224214795

`∩[A106963(n+1), A141883(n+1)]`
-/

namespace A325074.P14696457151224214795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P14696457151224214795

/-! ## A325074.P2294116577711613478

`∩[A045457(n+1), A107219(n+1)]`
-/

namespace A325074.P2294116577711613478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P2294116577711613478

/-! ## A325074.P10235786870188184968

`∩[A106963(n+1), A327753(n+1)]`
-/

namespace A325074.P10235786870188184968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P10235786870188184968

/-! ## A325074.P11518122863039486174

`∩[A107219(n+1), A327753(n+1)]`
-/

namespace A325074.P11518122863039486174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P11518122863039486174

/-! ## A325074.P15115702336495737983

`∩[A004618(n+1), A106963(n+1)]`
-/

namespace A325074.P15115702336495737983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P15115702336495737983

/-! ## A325074.P5710666218754152982

`∩[A004618(n+1), A107219(n+1)]`
-/

namespace A325074.P5710666218754152982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P5710666218754152982

/-! ## A325074.P3963759010217574050

`∩[A040105(n+1), A141883(n+1)]`
-/

namespace A325074.P3963759010217574050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P3963759010217574050

/-! ## A325074.P13671368202479272739

`∩[A045435(n+1), A106963(n+1)]`
-/

namespace A325074.P13671368202479272739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P13671368202479272739

/-! ## A325074.P4452158819825324376

`∩[A045413(n+1), A107219(n+1)]`
-/

namespace A325074.P4452158819825324376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P4452158819825324376

/-! ## A325074.P5614238923468061385

`∩[A045435(n+1), A107219(n+1)]`
-/

namespace A325074.P5614238923468061385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P5614238923468061385

/-! ## A325074.P10844348125986207916

`∩[A045378(n+1), A106963(n+1)]`
-/

namespace A325074.P10844348125986207916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P10844348125986207916

/-! ## A325074.P14112277538461456625

`∩[A045356(n+1), A107219(n+1)]`
-/

namespace A325074.P14112277538461456625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P14112277538461456625

/-! ## A325074.P10556957319313452748

`∩[A045378(n+1), A107219(n+1)]`
-/

namespace A325074.P10556957319313452748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P10556957319313452748

/-! ## A325074.P8184607048847333782

`∩[A042991(n+1), A107219(n+1)]`
-/

namespace A325074.P8184607048847333782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P8184607048847333782

/-! ## A325074.P13045931965472260219

`∩[A045327(n+1), A106963(n+1)]`
-/

namespace A325074.P13045931965472260219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P13045931965472260219

/-! ## A325074.P17543722112111872135

`∩[A045327(n+1), A107219(n+1)]`
-/

namespace A325074.P17543722112111872135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107219 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325074.P17543722112111872135

/-!
# A325075: Prime numbers congruent to 1, 16 or 22 modulo 39 representable by both x^2 + x*y + 10*y^2 and x^2 + x*y + 127*y^2.

The programs for A325075, there is no canonical definition to state claims against.
-/

/-! ## A325075.P17655804118683366686

`∩[A033227(n+1), A092476(n+1)]`
-/

namespace A325075.P17655804118683366686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325075.P17655804118683366686

/-!
# A325076: Prime numbers congruent to 1, 16 or 22 modulo 39 neither representable by x^2 + x*y + 10*y^2 nor by x^2 + x*y + 127*y^2.

The programs for A325076, there is no canonical definition to state claims against.
-/

/-! ## A325076.P8590987754727233448

`A272406(A335192(2*n+7)-A302246(n+1))`
-/

namespace A325076.P8590987754727233448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272406 (A335192 (2 * n + 7) - A302246 (n + 1)).toNat

end

end A325076.P8590987754727233448

/-!
# A325077: Prime numbers congruent to 4, 10 or 25 modulo 39 representable by x^2 + x*y + 10*y^2.

The programs for A325077, there is no canonical definition to state claims against.
-/

/-! ## A325077.P212097167353490717

`filter[A033227(n+1), A144599(#)]`
-/

namespace A325077.P212097167353490717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144599 (f1 j).toNat = 1) n)

end

end A325077.P212097167353490717

/-! ## A325077.P15136119327060818135

`∩[A106888(n+1), A196670(n+1)]`
-/

namespace A325077.P15136119327060818135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106888 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325077.P15136119327060818135

/-!
# A325078: Prime numbers congruent to 4, 10 or 25 modulo 39 representable by x^2 + x*y + 127*y^2.

The programs for A325078, there is no canonical definition to state claims against.
-/

/-! ## A325078.P12327329521027490506

`filter[A106884(n+1), A144599(#)]`
-/

namespace A325078.P12327329521027490506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144599 (f1 j).toNat = 1) n)

end

end A325078.P12327329521027490506

/-!
# A325079: Prime numbers congruent to 1, 16, 26, 31 or 36 modulo 55 representable by both x^2 + x*y + 14*y^2 and x^2 + x*y + 69*y^2.

The programs for A325079, there is no canonical definition to state claims against.
-/

/-! ## A325079.P7381844415507541928

`∩[A030430(n+1), A033235(n+1)]`
-/

namespace A325079.P7381844415507541928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P7381844415507541928

/-! ## A325079.P16030192924726723963

`∩[A033235(n+1), A045453(n+1)]`
-/

namespace A325079.P16030192924726723963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P16030192924726723963

/-! ## A325079.P10606769245128848594

`∩[A033235(n+1), A090756(n+1)]`
-/

namespace A325079.P10606769245128848594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P10606769245128848594

/-! ## A325079.P6573506210075925625

`∩[A033235(n+1), A327752(n+1)]`
-/

namespace A325079.P6573506210075925625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P6573506210075925625

/-! ## A325079.P17278461195977085308

`∩[A004615(n+1), A033235(n+1)]`
-/

namespace A325079.P17278461195977085308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P17278461195977085308

/-! ## A325079.P18404448945662483295

`∩[A033235(n+1), A045407(n+1)]`
-/

namespace A325079.P18404448945662483295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P18404448945662483295

/-! ## A325079.P17371583949928190399

`∩[A033235(n+1), A045429(n+1)]`
-/

namespace A325079.P17371583949928190399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045429 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P17371583949928190399

/-! ## A325079.P6944080094013637901

`∩[A033235(n+1), A045349(n+1)]`
-/

namespace A325079.P6944080094013637901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P6944080094013637901

/-! ## A325079.P1625043717897786239

`∩[A033235(n+1), A045372(n+1)]`
-/

namespace A325079.P1625043717897786239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P1625043717897786239

/-! ## A325079.P16485374107191603268

`∩[A033235(n+1), A042986(n+1)]`
-/

namespace A325079.P16485374107191603268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P16485374107191603268

/-! ## A325079.P7442620418260434367

`∩[A033235(n+1), A045321(n+1)]`
-/

namespace A325079.P7442620418260434367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045321 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P7442620418260434367

/-! ## A325079.P11275067379946105809

`∩[A033235(n+1), A354935(n+1)]`
-/

namespace A325079.P11275067379946105809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354935 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P11275067379946105809

/-! ## A325079.P1345422087937917060

`∩[A033235(n+1), A331194(n+1)]`
-/

namespace A325079.P1345422087937917060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P1345422087937917060

/-! ## A325079.P17947246744460246398

`∩[A033235(n+1), A017281(n)]`
-/

namespace A325079.P17947246744460246398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P17947246744460246398

/-! ## A325079.P12432581884253737664

`∩[A033235(n+1), A277588(n+1)]`
-/

namespace A325079.P12432581884253737664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P12432581884253737664

/-! ## A325079.P6643584227516976431

`∩[A033235(n+1), A225297(n+1)]`
-/

namespace A325079.P6643584227516976431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P6643584227516976431

/-! ## A325079.P12082900467276075670

`filter[A033235(n+1), A185705(#)]`
-/

namespace A325079.P12082900467276075670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185705 (f1 j).toNat = 1) n)

end

end A325079.P12082900467276075670

/-! ## A325079.P8091510377273765025

`∩[A033235(n+1), A105179(n+1)]`
-/

namespace A325079.P8091510377273765025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P8091510377273765025

/-! ## A325079.P9752418227131637846

`∩[A033235(n+1), A016861(n)]`
-/

namespace A325079.P9752418227131637846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P9752418227131637846

/-! ## A325079.P1845322182514077601

`∩[A033235(n+1), A063097(n+1)]`
-/

namespace A325079.P1845322182514077601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325079.P1845322182514077601

/-!
# A325080: Prime numbers congruent to 1, 16, 26, 31 or 36 modulo 55 neither representable by x^2 + x*y + 14*y^2 nor by x^2 + x*y + 69*y^2.

The programs for A325080, there is no canonical definition to state claims against.
-/

/-! ## A325080.P17903114459174663561

`∩[A017377(n)+12, A106908(n+2)]`
-/

namespace A325080.P17903114459174663561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n + 12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325080.P17903114459174663561

/-! ## A325080.P14253441859984259143

`filter[A106908(n+3), A185705(#)]`
-/

namespace A325080.P14253441859984259143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185705 (f1 j).toNat = 1) n)

end

end A325080.P14253441859984259143

/-! ## A325080.P2658534672266320494

`∩[A106908(n+1), A016861(n+4)]`
-/

namespace A325080.P2658534672266320494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 (n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325080.P2658534672266320494

/-! ## A325080.P3363043681100937883

`∩[A106908(n+1), A103486(n+2)]`
-/

namespace A325080.P3363043681100937883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103486 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325080.P3363043681100937883

/-! ## A325080.P10605539676976460213

`filter[A106908(n+3), A112713(#)]`
-/

namespace A325080.P10605539676976460213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112713 (f1 j).toNat = 1) n)

end

end A325080.P10605539676976460213

/-!
# A325081: Prime numbers congruent to 4, 9, 14, 34 or 49 modulo 55 representable by x^2 + x*y + 14*y^2.

The programs for A325081, there is no canonical definition to state claims against.
-/

/-! ## A325081.P7698722928592660350

`∩[A030433(n+1), A033235(n+1)]`
-/

namespace A325081.P7698722928592660350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P7698722928592660350

/-! ## A325081.P3646534678904811135

`∩[A033235(n+1), A045457(n+1)]`
-/

namespace A325081.P3646534678904811135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P3646534678904811135

/-! ## A325081.P16578252266099140952

`∩[A033235(n+1), A327753(n+1)]`
-/

namespace A325081.P16578252266099140952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P16578252266099140952

/-! ## A325081.P8881433117253529628

`∩[A004618(n+1), A033235(n+1)]`
-/

namespace A325081.P8881433117253529628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P8881433117253529628

/-! ## A325081.P4613855618799251269

`∩[A033235(n+1), A045413(n+1)]`
-/

namespace A325081.P4613855618799251269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P4613855618799251269

/-! ## A325081.P5623769753947671073

`∩[A033235(n+1), A045435(n+1)]`
-/

namespace A325081.P5623769753947671073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P5623769753947671073

/-! ## A325081.P9864133090277358805

`∩[A033235(n+1), A045356(n+1)]`
-/

namespace A325081.P9864133090277358805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045356 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P9864133090277358805

/-! ## A325081.P16302171412408409176

`∩[A033235(n+1), A045378(n+1)]`
-/

namespace A325081.P16302171412408409176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P16302171412408409176

/-! ## A325081.P1746457119810502799

`∩[A033235(n+1), A042991(n+1)]`
-/

namespace A325081.P1746457119810502799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P1746457119810502799

/-! ## A325081.P7964851039901701646

`∩[A033235(n+1), A045327(n+1)]`
-/

namespace A325081.P7964851039901701646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045327 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P7964851039901701646

/-! ## A325081.P7523282459114546589

`∩[A033235(n+1), A017377(n)]`
-/

namespace A325081.P7523282459114546589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P7523282459114546589

/-! ## A325081.P4306924328475877490

`∩[A033235(n+1), A190876(n+1)]`
-/

namespace A325081.P4306924328475877490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190876 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P4306924328475877490

/-! ## A325081.P2503886604720183103

`∩[A033235(n+1), A277596(n+1)]`
-/

namespace A325081.P2503886604720183103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277596 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P2503886604720183103

/-! ## A325081.P12495778403803694530

`filter[A033235(n+1), A185709(#)]`
-/

namespace A325081.P12495778403803694530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185709 (f1 j).toNat = 1) n)

end

end A325081.P12495778403803694530

/-! ## A325081.P17052183226419748074

`∩[A033235(n+1), A274685(n+1)]`
-/

namespace A325081.P17052183226419748074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P17052183226419748074

/-! ## A325081.P16397058173842352654

`∩[A033235(n+1), A016897(n)]`
-/

namespace A325081.P16397058173842352654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P16397058173842352654

/-! ## A325081.P4942135151477472890

`∩[A033235(n+1), A063093(n+1)]`
-/

namespace A325081.P4942135151477472890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P4942135151477472890

/-! ## A325081.P15517272417384699214

`∩[A033235(n+1), A268044(n+1)]`
-/

namespace A325081.P15517272417384699214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268044 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P15517272417384699214

/-! ## A325081.P14120648181414972941

`∩[A033235(n+1), A273669(n+1)]`
-/

namespace A325081.P14120648181414972941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P14120648181414972941

/-! ## A325081.P3480082001885397805

`∩[A033235(n+1), A277601(n+1)]`
-/

namespace A325081.P3480082001885397805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325081.P3480082001885397805

/-!
# A325082: Prime numbers congruent to 4, 9, 14, 34 or 49 modulo 55 representable by x^2 + x*y + 69*y^2.

The programs for A325082, there is no canonical definition to state claims against.
-/

/-! ## A325082.P7732886192135414654

`∩[A030433(n+1), A106908(n+1)]`
-/

namespace A325082.P7732886192135414654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P7732886192135414654

/-! ## A325082.P802903509441237017

`∩[A106908(n+1), A327753(n+1)]`
-/

namespace A325082.P802903509441237017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P802903509441237017

/-! ## A325082.P12877045036716196696

`∩[A004618(n+1), A106908(n+1)]`
-/

namespace A325082.P12877045036716196696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P12877045036716196696

/-! ## A325082.P4141477238401971334

`∩[A045435(n+1), A106908(n+1)]`
-/

namespace A325082.P4141477238401971334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P4141477238401971334

/-! ## A325082.P16384649499225255441

`∩[A045378(n+1), A106908(n+1)]`
-/

namespace A325082.P16384649499225255441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P16384649499225255441

/-! ## A325082.P18061827443852097622

`∩[A045327(n+1), A106908(n+1)]`
-/

namespace A325082.P18061827443852097622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P18061827443852097622

/-! ## A325082.P14777384045915785724

`∩[A106908(n+1), A017377(n)]`
-/

namespace A325082.P14777384045915785724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P14777384045915785724

/-! ## A325082.P15102824561684243727

`∩[A106908(n+1), A277596(n+1)]`
-/

namespace A325082.P15102824561684243727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277596 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P15102824561684243727

/-! ## A325082.P467018526047593164

`filter[A106908(n+1), A185709(#)]`
-/

namespace A325082.P467018526047593164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185709 (f1 j).toNat = 1) n)

end

end A325082.P467018526047593164

/-! ## A325082.P3638332212065058117

`∩[A106908(n+1), A274685(n+1)]`
-/

namespace A325082.P3638332212065058117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P3638332212065058117

/-! ## A325082.P15895873388208904632

`∩[A106908(n+1), A016897(n)]`
-/

namespace A325082.P15895873388208904632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P15895873388208904632

/-! ## A325082.P18125565460134044100

`∩[A106908(n+1), A268044(n+1)]`
-/

namespace A325082.P18125565460134044100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268044 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P18125565460134044100

/-! ## A325082.P3120430532749165119

`∩[A106908(n+1), A273669(n+1)]`
-/

namespace A325082.P3120430532749165119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P3120430532749165119

/-! ## A325082.P12602101745993962862

`∩[A106908(n+1), A277601(n+1)]`
-/

namespace A325082.P12602101745993962862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P12602101745993962862

/-! ## A325082.P5073733986652254597

`∩[A106908(n+1), A277548(n+1)]`
-/

namespace A325082.P5073733986652254597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277548 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P5073733986652254597

/-! ## A325082.P611152419460274624

`∩[A106908(n+1), A274397(n+1)]`
-/

namespace A325082.P611152419460274624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P611152419460274624

/-! ## A325082.P11935536231341145800

`∩[A106908(n+1), A297575(n+1)]`
-/

namespace A325082.P11935536231341145800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297575 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P11935536231341145800

/-! ## A325082.P2135576770095716784

`∩[A047204(n+1), A106908(n+1)]`
-/

namespace A325082.P2135576770095716784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047204 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325082.P2135576770095716784

/-!
# A325083: Prime numbers congruent to 1, 65 or 81 modulo 112 representable by both x^2 + 14*y^2 and x^2 + 448*y^2.

The programs for A325083, there is no canonical definition to state claims against.
-/

/-! ## A325083.P15159083126970451784

`filter[A033211(n+1), #%16]`
-/

namespace A325083.P15159083126970451784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033211 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 16 = 1) n)

end

end A325083.P15159083126970451784

/-! ## A325083.P4078873105722437283

`∩[A033211(n+1), A094407(n+1)]`
-/

namespace A325083.P4078873105722437283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P4078873105722437283

/-! ## A325083.P10594138863131417350

`∩[A094407(n+1), A107164(n+1)]`
-/

namespace A325083.P10594138863131417350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P10594138863131417350

/-! ## A325083.P9501637407775641036

`∩[A107164(n+1), A214588(n+1)]`
-/

namespace A325083.P9501637407775641036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P9501637407775641036

/-! ## A325083.P8527219737463395060

`∩[A033211(n+1), A158057(n)]`
-/

namespace A325083.P8527219737463395060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P8527219737463395060

/-! ## A325083.P8091440536993122421

`∩[A107164(n+1), A158057(n)]`
-/

namespace A325083.P8091440536993122421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P8091440536993122421

/-! ## A325083.P6903093141509740140

`∩[A033211(n+1), A319281(n+1)]`
-/

namespace A325083.P6903093141509740140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P6903093141509740140

/-! ## A325083.P3454335708075232291

`∩[A107164(n+1), A319281(n+1)]`
-/

namespace A325083.P3454335708075232291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P3454335708075232291

/-! ## A325083.P7589604443077865701

`∩[A107164(n+1), A273312(n)]`
-/

namespace A325083.P7589604443077865701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273312 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325083.P7589604443077865701

/-!
# A325084: Prime numbers congruent to 1, 65 or 81 modulo 112 neither representable by x^2 + 14*y^2 nor by x^2 + 448*y^2.

The programs for A325084, there is no canonical definition to state claims against.
-/

/-! ## A325084.P7450546849840016095

`∩[A094407(n+1), A106917(n+1)]`
-/

namespace A325084.P7450546849840016095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325084.P7450546849840016095

/-! ## A325084.P16025009207856225569

`∩[A106917(n+1), A158057(n)]`
-/

namespace A325084.P16025009207856225569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325084.P16025009207856225569

/-! ## A325084.P10795513522041994978

`∩[A106917(n+1), A319281(n+1)]`
-/

namespace A325084.P10795513522041994978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325084.P10795513522041994978

/-! ## A325084.P16540107571149020311

`∩[A106917(n+1), A151977(n+1)]`
-/

namespace A325084.P16540107571149020311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325084.P16540107571149020311

/-! ## A325084.P3999585323195270464

`∩[A020675(n+1), A094407(n+1)]`
-/

namespace A325084.P3999585323195270464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325084.P3999585323195270464

/-! ## A325084.P4884634439198083196

`∩[A106917(n+1), A247061(n+1)]`
-/

namespace A325084.P4884634439198083196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325084.P4884634439198083196

/-!
# A325085: Prime numbers congruent to 9, 25 or 57 modulo 112 representable by x^2 + 14*y^2.

The programs for A325085, there is no canonical definition to state claims against.
-/

/-! ## A325085.P9999418106661077298

`∩[A033211(n+1), A105126(n+1)]`
-/

namespace A325085.P9999418106661077298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325085.P9999418106661077298

/-! ## A325085.P10026778181038096192

`∩[A105126(n+1), A107164(n+1)]`
-/

namespace A325085.P10026778181038096192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325085.P10026778181038096192

/-! ## A325085.P1342252573218047446

`∩[A107164(n+1), A273312(n)+2]`
-/

namespace A325085.P1342252573218047446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273312 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325085.P1342252573218047446

/-! ## A325085.P11998113334822711593

`∩[A107164(n+1), A273420(n)]`
-/

namespace A325085.P11998113334822711593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325085.P11998113334822711593

/-! ## A325085.P8612115635223946971

`∩[A107164(n+1), A273834(n)]`
-/

namespace A325085.P8612115635223946971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273834 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325085.P8612115635223946971

/-!
# A325086: Prime numbers congruent to 9, 25 or 57 modulo 112 representable by x^2 + 448*y^2.

The programs for A325086, there is no canonical definition to state claims against.
-/

/-! ## A325086.P4687973879569816993

`∩[A105126(n+1), A106917(n+1)]`
-/

namespace A325086.P4687973879569816993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325086.P4687973879569816993

/-! ## A325086.P18058763845319639187

`∩[A020675(n+1), A105126(n+1)]`
-/

namespace A325086.P18058763845319639187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325086.P18058763845319639187

/-! ## A325086.P13980461832697272302

`∩[A273834(2*n), A106917(n+1)]`
-/

namespace A325086.P13980461832697272302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273834 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325086.P13980461832697272302

/-! ## A325086.P1723035736338188502

`∩[A004273(A047599(2*(n+1))), A106917(n+1)]`
-/

namespace A325086.P1723035736338188502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A047599 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325086.P1723035736338188502

/-!
# A325088: Prime numbers congruent to 1 or 169 modulo 240 representable neither by x^2 + 150*y^2 nor by x^2 + 960*y^2.

The programs for A325088, there is no canonical definition to state claims against.
-/

/-! ## A325088.P8945955082109305816

`p?[A151509(n)*A227863(n+1)]`
-/

namespace A325088.P8945955082109305816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151509 n * A227863 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A325088.P8945955082109305816

/-!
# A325090: Prime numbers congruent to 49 or 121 modulo 240 representable by x^2 + 960*y^2.

The programs for A325090, there is no canonical definition to state claims against.
-/

/-! ## A325090.P2314412499757378145

`A139502(eq[3, A155043(n)])`
-/

namespace A325090.P2314412499757378145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155043 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139502 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325090.P2314412499757378145

/-!
# A325091: Heinz numbers of integer partitions of powers of 2.

The programs for A325091, the canonical program `A325091.P12165967848915227503` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325091 has offset 1).

The definition of A325091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 408 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325091.P12165967848915227503

`lt[∏{p}[A056239(n+1), #], 3]+1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325091

/-- `lt[∏{p}[A056239(n+1), #], 3]+1` -/
def P12165967848915227503.Spec : Prop :=
  ∀ n, (P12165967848915227503.a n : ℤ) = A325091 (n + 1)

theorem P12165967848915227503.correct : P12165967848915227503.Spec := by
  intro n
  simp only [A325091, Nat.add_sub_cancel]

end A325091

/-! ## A325091.P11017719524520240045

`eq[0, A276167(A056239(n+1))]+1`
-/

namespace A325091.P11017719524520240045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276167 (A056239 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325091.P11017719524520240045

namespace A325091

/-- `eq[0, A276167(A056239(n+1))]+1` -/
def P11017719524520240045.Spec : Prop :=
  ∀ n, (P11017719524520240045.a n : ℤ) = A325091 (n + 1)

end A325091

/-! ## A325091.P3166366248110877818

`record[A103517(n)/A001316(A056239(n+1))]`
-/

namespace A325091.P3166366248110877818
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103517 n : ℚ) / (A001316 (A056239 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325091.P3166366248110877818

namespace A325091

/-- `record[A103517(n)/A001316(A056239(n+1))]` -/
def P3166366248110877818.Spec : Prop :=
  ∀ n, P3166366248110877818.a n = (A325091 (n + 1) : ℚ)

end A325091

/-! ## A325091.P9919076972064907649

`record[A000027(n+1)/A294442(A056239(n+1))]`
-/

namespace A325091.P9919076972064907649
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A294442 (A056239 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325091.P9919076972064907649

namespace A325091

/-- `record[A000027(n+1)/A294442(A056239(n+1))]` -/
def P9919076972064907649.Spec : Prop :=
  ∀ n, P9919076972064907649.a n = (A325091 (n + 1) : ℚ)

end A325091

/-! ## A325091.P6210620060247710902

`eq[1, A294442(A056239(n+1)²)]+1`
-/

namespace A325091.P6210620060247710902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294442 (A056239 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325091.P6210620060247710902

namespace A325091

/-- `eq[1, A294442(A056239(n+1)²)]+1` -/
def P6210620060247710902.Spec : Prop :=
  ∀ n, (P6210620060247710902.a n : ℤ) = A325091 (n + 1)

end A325091

/-! ## A325091.P18078816254793498468

`record[(1-A001489(n))/A294442(A056239(n+1)²)]`
-/

namespace A325091.P18078816254793498468
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A001489 n : ℚ) / (A294442 (A056239 (n + 1) ^ 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325091.P18078816254793498468

namespace A325091

/-- `record[(1-A001489(n))/A294442(A056239(n+1)²)]` -/
def P18078816254793498468.Spec : Prop :=
  ∀ n, P18078816254793498468.a n = (A325091 (n + 1) : ℚ)

end A325091

/-!
# A325092: Heinz numbers of integer partitions of powers of 2 into powers of 2.

The programs for A325092, there is no canonical definition to state claims against.
-/

/-! ## A325092.P1977172406993509341

`∩[A318400(n+1), A325091(n+1)]`
-/

namespace A325092.P1977172406993509341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325092.P1977172406993509341

/-! ## A325092.P10012907266277829315

`∩[A325091(n+1), A326841(n+1)]`
-/

namespace A325092.P10012907266277829315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325092.P10012907266277829315

/-! ## A325092.P2746219937207613851

`A115180(A002984(n)*A115205(n))`
-/

namespace A325092.P2746219937207613851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115180 (A002984 n * A115205 n).toNat

end

end A325092.P2746219937207613851

/-!
# A325093: Heinz numbers of integer partitions into distinct powers of 2.

The programs for A325093, there is no canonical definition to state claims against.
-/

/-! ## A325093.P7195294955505758920

`∩[A302597(n+1), A318400(n+1)]`
-/

namespace A325093.P7195294955505758920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P7195294955505758920

/-! ## A325093.P17540166325825592108

`∩[A302597(n+1), A356955(n+1)]`
-/

namespace A325093.P17540166325825592108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P17540166325825592108

/-! ## A325093.P3349362105553203245

`∩[A318400(n+1), A382426(n+1)]`
-/

namespace A325093.P3349362105553203245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P3349362105553203245

/-! ## A325093.P9592446701037043739

`∩[A356955(n+1), A382426(n+1)]`
-/

namespace A325093.P9592446701037043739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P9592446701037043739

/-! ## A325093.P9223114833129972993

`record[A007913(A318400(1+n))]`
-/

namespace A325093.P9223114833129972993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A318400 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325093.P9223114833129972993

/-! ## A325093.P2206409795685551589

`filter[A318400(1+n), A008966(#)]`
-/

namespace A325093.P2206409795685551589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A325093.P2206409795685551589

/-! ## A325093.P5845038856528077569

`∩[A005117(n+1), A318400(n+1)]`
-/

namespace A325093.P5845038856528077569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P5845038856528077569

/-! ## A325093.P4452100176096348433

`∩[A302597(n+1), A320456(n+1)]`
-/

namespace A325093.P4452100176096348433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320456 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P4452100176096348433

/-! ## A325093.P12178463967607746625

`∩[A318400(n+1), A325100(n+1)]`
-/

namespace A325093.P12178463967607746625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325100 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P12178463967607746625

/-! ## A325093.P14715141817994199238

`∩[A318400(n+1), A322846(n+1)]`
-/

namespace A325093.P14715141817994199238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325093.P14715141817994199238

/-!
# A325094: Write n as a sum of distinct powers of 2, then take the primes of those powers of 2 and multiply them together.

The programs for A325094, there is no canonical definition to state claims against.
-/

/-! ## A325094.P6167867824841680483

`A353842(2*a(n-1))` with `a(0)=1`
-/

namespace A325094.P6167867824841680483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A353842 (2 * a (n - 1)).toNat

end

end A325094.P6167867824841680483

/-! ## A325094.P3732565844102348520

`A019565(A253317(n+1))`
-/

namespace A325094.P3732565844102348520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A253317 (n + 1)).toNat

end

end A325094.P3732565844102348520

/-! ## A325094.P15415900609374471603

`∏{p}[A001317(n), A019565(A004526(#))]`
-/

namespace A325094.P15415900609374471603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A019565 (A004526 p).toNat

end

end A325094.P15415900609374471603

/-! ## A325094.P5742625212285739534

`A364925(A001317(n))`
-/

namespace A325094.P5742625212285739534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364925 (A001317 n).toNat

end

end A325094.P5742625212285739534

/-! ## A325094.P10589934104458722513

`A359587(A050614(n))`
-/

namespace A325094.P10589934104458722513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359587 (A050614 n).toNat

end

end A325094.P10589934104458722513

/-!
# A325095: Number of subsets of {1...n} with no binary carries.

The programs for A325095, the canonical program `A325095.P4478772866640746713` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325095 has offset 0).

The definition of A325095 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325095.P4478772866640746713

`a(n-1)+a(A115378(n))` with `a(0)=1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A325095

/-- `a(n-1)+a(A115378(n))` -/
def P4478772866640746713.Spec : Prop :=
  ∀ n, (P4478772866640746713.a n : ℤ) = A325095 n

theorem P4478772866640746713.correct : P4478772866640746713.Spec := by
  intro n
  simp only [A325095]

end A325095

/-! ## A325095.P10895355394112831190

`a(n-1)+a(A080100(n)-1)` with `a(0)=1`
-/

namespace A325095.P10895355394112831190
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (A080100 n - 1).toNat

end

end A325095.P10895355394112831190

namespace A325095

/-- `a(n-1)+a(A080100(n)-1)` -/
def P10895355394112831190.Spec : Prop :=
  ∀ n, (P10895355394112831190.a n : ℤ) = A325095 n

end A325095

/-! ## A325095.P5522355869495344099

`∑[A000110(A008687(1+n))]`
-/

namespace A325095.P5522355869495344099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A008687 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P5522355869495344099

namespace A325095

/-- `∑[A000110(A008687(1+n))]` -/
def P5522355869495344099.Spec : Prop :=
  ∀ n, P5522355869495344099.a n = A325095 n

end A325095

/-! ## A325095.P4396186997999762956

`∑[A000110(A080791(n)+1)]`
-/

namespace A325095.P4396186997999762956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A080791 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P4396186997999762956

namespace A325095

/-- `∑[A000110(A080791(n)+1)]` -/
def P4396186997999762956.Spec : Prop :=
  ∀ n, P4396186997999762956.a n = A325095 n

end A325095

/-! ## A325095.P1025291744449661520

`∑[A000110(A023416(n)+1)]-1`
-/

namespace A325095.P1025291744449661520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A023416 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A325095.P1025291744449661520

namespace A325095

/-- `∑[A000110(A023416(n)+1)]-1` -/
def P1025291744449661520.Spec : Prop :=
  ∀ n, P1025291744449661520.a n = A325095 n

end A325095

/-! ## A325095.P13224021372409756235

`∑[A318360(A267584(n))]`
-/

namespace A325095.P13224021372409756235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318360 (A267584 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P13224021372409756235

namespace A325095

/-- `∑[A318360(A267584(n))]` -/
def P13224021372409756235.Spec : Prop :=
  ∀ n, P13224021372409756235.a n = A325095 n

end A325095

/-! ## A325095.P3123664074932024768

`∑[A000110(A023416(2*n))]`
-/

namespace A325095.P3123664074932024768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A023416 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P3123664074932024768

namespace A325095

/-- `∑[A000110(A023416(2*n))]` -/
def P3123664074932024768.Spec : Prop :=
  ∀ n, P3123664074932024768.a n = A325095 n

end A325095

/-! ## A325095.P6588105239387950982

`∑[A000110(A080791(2*n))]`
-/

namespace A325095.P6588105239387950982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A080791 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P6588105239387950982

namespace A325095

/-- `∑[A000110(A080791(2*n))]` -/
def P6588105239387950982.Spec : Prop :=
  ∀ n, P6588105239387950982.a n = A325095 n

end A325095

/-! ## A325095.P17179974713860358816

`∑[A050315(A080100(2*n)-1)]`
-/

namespace A325095.P17179974713860358816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050315 (A080100 (2 * n) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P17179974713860358816

namespace A325095

/-- `∑[A050315(A080100(2*n)-1)]` -/
def P17179974713860358816.Spec : Prop :=
  ∀ n, P17179974713860358816.a n = A325095 n

end A325095

/-! ## A325095.P1029015752760431721

`∑[A050315(A115378(A080100(2*n)))]`
-/

namespace A325095.P1029015752760431721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050315 (A115378 (A080100 (2 * n)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P1029015752760431721

namespace A325095

/-- `∑[A050315(A115378(A080100(2*n)))]` -/
def P1029015752760431721.Spec : Prop :=
  ∀ n, P1029015752760431721.a n = A325095 n

end A325095

/-! ## A325095.P17589383275344629843

`∑[A000110(A001222(A163511(n)))]`
-/

namespace A325095.P17589383275344629843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A001222 (A163511 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325095.P17589383275344629843

namespace A325095

/-- `∑[A000110(A001222(A163511(n)))]` -/
def P17589383275344629843.Spec : Prop :=
  ∀ n, P17589383275344629843.a n = A325095 n

end A325095

/-! ## A325095.P16022671195782760952

`fp[log2(A326701(n+2))]`
-/

namespace A325095.P16022671195782760952
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A326701 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A325095.P16022671195782760952

namespace A325095

/-- `fp[log2(A326701(n+2))]` -/
def P16022671195782760952.Spec : Prop :=
  ∀ n, (P16022671195782760952.a n : ℤ) = A325095 n

end A325095

/-!
# A325096: Number of maximal subsets of {1...n} with no binary carries.

The programs for A325096, there is no canonical definition to state claims against.
-/

/-! ## A325096.P6248451690691290272

`∑[A109036(A000120(n)^A080100(n))]`
-/

namespace A325096.P6248451690691290272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109036 (SequenceMachineLib.roundAway ((A000120 n : ℚ) ^ (A080100 n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325096.P6248451690691290272

/-!
# A325097: Heinz numbers of integer partitions whose distinct parts have no binary carries.

The programs for A325097, the canonical program `A325097.P9664789523341042487` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325097 has offset 1).

The definition of A325097 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6384 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325097.P9664789523341042487

`eq[1, A318762(A007947(n+1))%2]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325097

/-- `eq[1, A318762(A007947(n+1))%2]+1` -/
def P9664789523341042487.Spec : Prop :=
  ∀ n, (P9664789523341042487.a n : ℤ) = A325097 (n + 1)

theorem P9664789523341042487.correct : P9664789523341042487.Spec := by
  intro n
  simp only [A325097, Nat.add_sub_cancel]

end A325097

/-! ## A325097.P1994827257677436683

`eq[2, A020639(A318762(∏{p}[n+1, #])+3)]+1`
-/

namespace A325097.P1994827257677436683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A318762 (∏ p ∈ Nat.primeFactors (f3 n), p) + 3).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325097.P1994827257677436683

namespace A325097

/-- `eq[2, A020639(A318762(∏{p}[n+1, #])+3)]+1` -/
def P1994827257677436683.Spec : Prop :=
  ∀ n, (P1994827257677436683.a n : ℤ) = A325097 (n + 1)

end A325097

/-! ## A325097.P13733325807701364406

`A371455(n+1)%A002762(n)`
-/

namespace A325097.P13733325807701364406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A371455 (n + 1)) (A002762 n)

end

end A325097.P13733325807701364406

namespace A325097

/-- `A371455(n+1)%A002762(n)` -/
def P13733325807701364406.Spec : Prop :=
  ∀ n, P13733325807701364406.a n = A325097 (n + 1)

end A325097

/-! ## A325097.P12314408943322464363

`and(A359082(n+1), A371455(n+1))`
-/

namespace A325097.P12314408943322464363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A359082 (n + 1)) (A371455 (n + 1))

end

end A325097.P12314408943322464363

namespace A325097

/-- `and(A359082(n+1), A371455(n+1))` -/
def P12314408943322464363.Spec : Prop :=
  ∀ n, P12314408943322464363.a n = A325097 (n + 1)

end A325097

/-! ## A325097.P14466631382599358913

`and(A117060(n+1), A371455(n+1))`
-/

namespace A325097.P14466631382599358913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A117060 (n + 1)) (A371455 (n + 1))

end

end A325097.P14466631382599358913

namespace A325097

/-- `and(A117060(n+1), A371455(n+1))` -/
def P14466631382599358913.Spec : Prop :=
  ∀ n, P14466631382599358913.a n = A325097 (n + 1)

end A325097

