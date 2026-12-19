import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C001
import Seq.B006.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A183300: Positive integers not of the form 2n^2.

The programs for A183300, the canonical program `A183300.P1877934119881250041` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183300 has offset 1).

The definition of A183300 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183300.P1877934119881250041

`n+1+floor(sqrt((n+1)/2)+1/4)`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183300

/-- `n+1+floor(sqrt((n+1)/2)+1/4)` -/
def P1877934119881250041.Spec : Prop :=
  ∀ n, P1877934119881250041.a n = A183300 (n + 1)

theorem P1877934119881250041.correct : P1877934119881250041.Spec := by
  intro n
  simp only [A183300, Nat.add_sub_cancel]

end A183300

/-! ## A183300.P674714400766903593

`∑[T(n-2,k)!]` with `a(0)=1, a(1)=2`
-/

namespace A183300.P674714400766903593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  Nat.factorial (SequenceMachineLib.triUp2 f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183300.P674714400766903593

namespace A183300

/-- `∑[T(n-2,k)!]` -/
def P674714400766903593.Spec : Prop :=
  ∀ n, (P674714400766903593.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P5697256545437583488

`comp[∑[record[lcm(2, n)]]]`
-/

namespace A183300.P5697256545437583488
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P5697256545437583488

namespace A183300

/-- `comp[∑[record[lcm(2, n)]]]` -/
def P5697256545437583488.Spec : Prop :=
  ∀ n, (P5697256545437583488.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P7645021907267868785

`comp[2*col(n)²]`
-/

namespace A183300.P7645021907267868785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.triCol n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P7645021907267868785

namespace A183300

/-- `comp[2*col(n)²]` -/
def P7645021907267868785.Spec : Prop :=
  ∀ n, (P7645021907267868785.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P11140691992690037345

`comp[2*row(n)²]`
-/

namespace A183300.P11140691992690037345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.triRow n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P11140691992690037345

namespace A183300

/-- `comp[2*row(n)²]` -/
def P11140691992690037345.Spec : Prop :=
  ∀ n, (P11140691992690037345.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P2194357920287180302

`comp[2*xor(1, n)²]`
-/

namespace A183300.P2194357920287180302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor 1 n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P2194357920287180302

namespace A183300

/-- `comp[2*xor(1, n)²]` -/
def P2194357920287180302.Spec : Prop :=
  ∀ n, (P2194357920287180302.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P6823565637826033673

`fp[n-sqrt(n/2)]`
-/

namespace A183300.P6823565637826033673
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - Real.sqrt ((n : ℚ) / 2 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A183300.P6823565637826033673

namespace A183300

/-- `fp[n-sqrt(n/2)]` -/
def P6823565637826033673.Spec : Prop :=
  ∀ n, (P6823565637826033673.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P1748589000436495356

`comp[2*col(n)^2]`
-/

namespace A183300.P1748589000436495356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.triCol n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P1748589000436495356

namespace A183300

/-- `comp[2*col(n)^2]` -/
def P1748589000436495356.Spec : Prop :=
  ∀ n, (P1748589000436495356.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P11543360933308756844

`comp[C(2*n, 2)+n]`
-/

namespace A183300.P11543360933308756844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P11543360933308756844

namespace A183300

/-- `comp[C(2*n, 2)+n]` -/
def P11543360933308756844.Spec : Prop :=
  ∀ n, (P11543360933308756844.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P8024204735487530579

`comp[n^gcd(2, n)]/2`
-/

namespace A183300.P8024204735487530579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.gcd 2 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) / 2

end

end A183300.P8024204735487530579

namespace A183300

/-- `comp[n^gcd(2, n)]/2` -/
def P8024204735487530579.Spec : Prop :=
  ∀ n, P8024204735487530579.a n = (A183300 (n + 1) : ℚ)

end A183300

/-! ## A183300.P7618660184283073479

`fp[C(2*n, 2)]+n`
-/

namespace A183300.P7618660184283073479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n

end

end A183300.P7618660184283073479

namespace A183300

/-- `fp[C(2*n, 2)]+n` -/
def P7618660184283073479.Spec : Prop :=
  ∀ n, (P7618660184283073479.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P17905293688757426611

`comp[col(n)²+col(n)²]`
-/

namespace A183300.P17905293688757426611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n ^ 2 + SequenceMachineLib.triCol n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183300.P17905293688757426611

namespace A183300

/-- `comp[col(n)²+col(n)²]` -/
def P17905293688757426611.Spec : Prop :=
  ∀ n, (P17905293688757426611.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P11402487678094608909

`comp[2*n²]%comp[∑[n]]`
-/

namespace A183300.P11402487678094608909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

end

end A183300.P11402487678094608909

namespace A183300

/-- `comp[2*n²]%comp[∑[n]]` -/
def P11402487678094608909.Spec : Prop :=
  ∀ n, (P11402487678094608909.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P8866562577758871682

`fp[n*(2*n-1)]+n`
-/

namespace A183300.P8866562577758871682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((2 * n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + n

end

end A183300.P8866562577758871682

namespace A183300

/-- `fp[n*(2*n-1)]+n` -/
def P8866562577758871682.Spec : Prop :=
  ∀ n, (P8866562577758871682.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P3708206827217649952

`floor(fp[∑[n]]/2+n+1)`
-/

namespace A183300.P3708206827217649952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℚ) / 2 + (n + 1 : ℚ)⌋

end

end A183300.P3708206827217649952

namespace A183300

/-- `floor(fp[∑[n]]/2+n+1)` -/
def P3708206827217649952.Spec : Prop :=
  ∀ n, P3708206827217649952.a n = A183300 (n + 1)

end A183300

/-! ## A183300.P8080043740222397442

`or(a(n-1)+1, char[∑[n]])` with `a(0)=1`
-/

namespace A183300.P8080043740222397442
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (a (n - 1) + 1) (if ∃ j, f1 j = n then 1 else 0)

end

end A183300.P8080043740222397442

namespace A183300

/-- `or(a(n-1)+1, char[∑[n]])` -/
def P8080043740222397442.Spec : Prop :=
  ∀ n, (P8080043740222397442.a n : ℤ) = A183300 (n + 1)

end A183300

/-! ## A183300.P3049335903723010650

`ceil(fp[∑[n+1]]/2+n+1)`
-/

namespace A183300.P3049335903723010650
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℚ) / 2 + (n + 1 : ℚ)⌉

end

end A183300.P3049335903723010650

namespace A183300

/-- `ceil(fp[∑[n+1]]/2+n+1)` -/
def P3049335903723010650.Spec : Prop :=
  ∀ n, P3049335903723010650.a n = A183300 (n + 1)

end A183300

/-! ## A183300.P7279542175618186681

`round(fp[∑[n+1]]/2+n+1)`
-/

namespace A183300.P7279542175618186681
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℚ) / 2 + (n + 1 : ℚ))

end

end A183300.P7279542175618186681

namespace A183300

/-- `round(fp[∑[n+1]]/2+n+1)` -/
def P7279542175618186681.Spec : Prop :=
  ∀ n, P7279542175618186681.a n = A183300 (n + 1)

end A183300

/-! ## A183300.P2158193236334086667

`fp[(n+1)*(2*n+1)]+n+1`
-/

namespace A183300.P2158193236334086667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n + 1

end

end A183300.P2158193236334086667

namespace A183300

/-- `fp[(n+1)*(2*n+1)]+n+1` -/
def P2158193236334086667.Spec : Prop :=
  ∀ n, (P2158193236334086667.a n : ℤ) = A183300 (n + 1)

end A183300

/-!
# A183301: Complement of A014105.

The programs for A183301, the canonical program `A183301.P14945938495758224027` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183301 has offset 1).

The definition of A183301 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183301.P14945938495758224027

`n+1+floor(sqrt(n/2))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183301

/-- `n+1+floor(sqrt(n/2))` -/
def P14945938495758224027.Spec : Prop :=
  ∀ n, P14945938495758224027.a n = A183301 (n + 1)

theorem P14945938495758224027.correct : P14945938495758224027.Spec := by
  intro n
  simp only [A183301, Nat.add_sub_cancel]

end A183301

/-! ## A183301.P11125122876041381465

`eq[0, abs(T(n-2,k))]` with `a(0)=1`
-/

namespace A183301.P11125122876041381465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A183301.P11125122876041381465

namespace A183301

/-- `eq[0, abs(T(n-2,k))]` -/
def P11125122876041381465.Spec : Prop :=
  ∀ n, (P11125122876041381465.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P2186630168915007362

`lt[-T(n-1,k), 1]` with `a(0)=1`
-/

namespace A183301.P2186630168915007362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -SequenceMachineLib.triUp f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A183301.P2186630168915007362

namespace A183301

/-- `lt[-T(n-1,k), 1]` -/
def P2186630168915007362.Spec : Prop :=
  ∀ n, (P2186630168915007362.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P9736222311331034747

`eq[0, -T(n-2,k)]` with `a(0)=1`
-/

namespace A183301.P9736222311331034747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  -SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183301.P9736222311331034747

namespace A183301

/-- `eq[0, -T(n-2,k)]` -/
def P9736222311331034747.Spec : Prop :=
  ∀ n, (P9736222311331034747.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P1202180896862522741

`eq[0, T(n-2,k)²]` with `a(0)=1`
-/

namespace A183301.P1202180896862522741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp2 f2 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A183301.P1202180896862522741

namespace A183301

/-- `eq[0, T(n-2,k)²]` -/
def P1202180896862522741.Spec : Prop :=
  ∀ n, (P1202180896862522741.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P16937892459457016924

`eq[0, sqrt(T(n-2,k))]` with `a(0)=1`
-/

namespace A183301.P16937892459457016924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f2 =>
  Real.sqrt (SequenceMachineLib.triUp2 f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A183301.P16937892459457016924

namespace A183301

/-- `eq[0, sqrt(T(n-2,k))]` -/
def P16937892459457016924.Spec : Prop :=
  ∀ n, (P16937892459457016924.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P8387093578057723191

`lt[T(n-2,k)², 1]` with `a(0)=1`
-/

namespace A183301.P8387093578057723191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp2 f1 n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A183301.P8387093578057723191

namespace A183301

/-- `lt[T(n-2,k)², 1]` -/
def P8387093578057723191.Spec : Prop :=
  ∀ n, (P8387093578057723191.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P15662834927124802502

`lt[sqrt(T(n-2,k)), 1]` with `a(0)=1`
-/

namespace A183301.P15662834927124802502
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.sqrt (SequenceMachineLib.triUp2 f1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A183301.P15662834927124802502

namespace A183301

/-- `lt[sqrt(T(n-2,k)), 1]` -/
def P15662834927124802502.Spec : Prop :=
  ∀ n, (P15662834927124802502.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P15942072606084942033

`lt[abs(T(n-2,k)), 2]` with `a(0)=3`
-/

namespace A183301.P15942072606084942033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.triUp2 f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A183301.P15942072606084942033

namespace A183301

/-- `lt[abs(T(n-2,k)), 2]` -/
def P15942072606084942033.Spec : Prop :=
  ∀ n, (P15942072606084942033.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P15221386414596797119

`eq[1, T(n-2,k)!]` with `a(0)=2`
-/

namespace A183301.P15221386414596797119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  Nat.factorial (SequenceMachineLib.triUp2 f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A183301.P15221386414596797119

namespace A183301

/-- `eq[1, T(n-2,k)!]` -/
def P15221386414596797119.Spec : Prop :=
  ∀ n, (P15221386414596797119.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P5006861058450029108

`eq[0, floor(T(n-2,k))]` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A183301.P5006861058450029108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A183301.P5006861058450029108

namespace A183301

/-- `eq[0, floor(T(n-2,k))]` -/
def P5006861058450029108.Spec : Prop :=
  ∀ n, (P5006861058450029108.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P10299477575252068938

`eq[0, ceil(T(n-2,k))]` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A183301.P10299477575252068938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A183301.P10299477575252068938

namespace A183301

/-- `eq[0, ceil(T(n-2,k))]` -/
def P10299477575252068938.Spec : Prop :=
  ∀ n, (P10299477575252068938.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P16138010295631876831

`lt[floor(T(n-2,k)), 1]` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A183301.P16138010295631876831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp2 f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A183301.P16138010295631876831

namespace A183301

/-- `lt[floor(T(n-2,k)), 1]` -/
def P16138010295631876831.Spec : Prop :=
  ∀ n, (P16138010295631876831.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P4475094224560280585

`lt[row(T(n-2,k)), 1]` with `a(0)=1`
-/

namespace A183301.P4475094224560280585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp2 f1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A183301.P4475094224560280585

namespace A183301

/-- `lt[row(T(n-2,k)), 1]` -/
def P4475094224560280585.Spec : Prop :=
  ∀ n, (P4475094224560280585.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P8888447159089564044

`eq[0, round(T(n-2,k))]` with `a(0)=-1`

`round` is left out, it is the identity on integers.
-/

namespace A183301.P8888447159089564044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183301.P8888447159089564044

namespace A183301

/-- `eq[0, round(T(n-2,k))]` -/
def P8888447159089564044.Spec : Prop :=
  ∀ n, (P8888447159089564044.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P7729815446418341703

`comp[C(or(1, n), 2)]`
-/

namespace A183301.P7729815446418341703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 n) 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183301.P7729815446418341703

namespace A183301

/-- `comp[C(or(1, n), 2)]` -/
def P7729815446418341703.Spec : Prop :=
  ∀ n, (P7729815446418341703.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P8260622343548947252

`comp[C(Δ[n²], 2)]`
-/

namespace A183301.P8260622343548947252
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183301.P8260622343548947252

namespace A183301

/-- `comp[C(Δ[n²], 2)]` -/
def P8260622343548947252.Spec : Prop :=
  ∀ n, (P8260622343548947252.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P7725105209840345779

`eq[0, 4*T(n-2,k)]` with `a(0)=1`
-/

namespace A183301.P7725105209840345779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  4 * SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A183301.P7725105209840345779

namespace A183301

/-- `eq[0, 4*T(n-2,k)]` -/
def P7725105209840345779.Spec : Prop :=
  ∀ n, (P7725105209840345779.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P13417626987293657515

`comp[∑{#}[2*n, #]]`
-/

namespace A183301.P13417626987293657515
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), k

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183301.P13417626987293657515

namespace A183301

/-- `comp[∑{#}[2*n, #]]` -/
def P13417626987293657515.Spec : Prop :=
  ∀ n, (P13417626987293657515.a n : ℤ) = A183301 (n + 1)

end A183301

/-! ## A183301.P3296210920312829748

`∑[runs[T(n-1,k-1)-T(n-1,k)]]` with `a(0)=1`
-/

namespace A183301.P3296210920312829748
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n - SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183301.P3296210920312829748

namespace A183301

/-- `∑[runs[T(n-1,k-1)-T(n-1,k)]]` -/
def P3296210920312829748.Spec : Prop :=
  ∀ n, (P3296210920312829748.a n : ℤ) = A183301 (n + 1)

end A183301

/-!
# A183302: Complement of A014106.

The programs for A183302, the canonical program `A183302.P991472531218603923` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183302 has offset 1).

The definition of A183302 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183302.P3638842651292107952

`lt[-T(n-1,k-1), 1]` with `a(0)=1`
-/

namespace A183302.P3638842651292107952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -SequenceMachineLib.triUpLeft f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A183302.P3638842651292107952

namespace A183302

/-- `lt[-T(n-1,k-1), 1]` -/
def P3638842651292107952.Spec : Prop :=
  ∀ n, (P3638842651292107952.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P5703847434352599109

`lt[1-T(n-1,k-1), 2]` with `a(0)=2`
-/

namespace A183302.P5703847434352599109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - SequenceMachineLib.triUpLeft f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A183302.P5703847434352599109

namespace A183302

/-- `lt[1-T(n-1,k-1), 2]` -/
def P5703847434352599109.Spec : Prop :=
  ∀ n, (P5703847434352599109.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P7794186460040028479

`∑[T(n-2,k-1)!]-1` with `a(0)=2`
-/

namespace A183302.P7794186460040028479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.factorial (SequenceMachineLib.triUp2Left f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A183302.P7794186460040028479

namespace A183302

/-- `∑[T(n-2,k-1)!]-1` -/
def P7794186460040028479.Spec : Prop :=
  ∀ n, P7794186460040028479.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P3254808164688130341

`lt[xor(T(n-1,k-1), -2), 1]` with `a(0)=1`
-/

namespace A183302.P3254808164688130341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.xor (SequenceMachineLib.triUpLeft f1 n) (-2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A183302.P3254808164688130341

namespace A183302

/-- `lt[xor(T(n-1,k-1), -2), 1]` -/
def P3254808164688130341.Spec : Prop :=
  ∀ n, (P3254808164688130341.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P7754644575410429212

`comp[∑[4*n]+n]`
-/

namespace A183302.P7754644575410429212
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183302.P7754644575410429212

namespace A183302

/-- `comp[∑[4*n]+n]` -/
def P7754644575410429212.Spec : Prop :=
  ∀ n, (P7754644575410429212.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P3566256053771167596

`fp[4*∑[n]]+n`
-/

namespace A183302.P3566256053771167596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n

end

end A183302.P3566256053771167596

namespace A183302

/-- `fp[4*∑[n]]+n` -/
def P3566256053771167596.Spec : Prop :=
  ∀ n, (P3566256053771167596.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P15537921132319498876

`∑[T(n-2,k-1)%2]+n` with `a(0)=1`
-/

namespace A183302.P15537921132319498876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A183302.P15537921132319498876

namespace A183302

/-- `∑[T(n-2,k-1)%2]+n` -/
def P15537921132319498876.Spec : Prop :=
  ∀ n, (P15537921132319498876.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P429167185570092257

`comp[C(2*n, 2)]-1`
-/

namespace A183302.P429167185570092257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 1

end

end A183302.P429167185570092257

namespace A183302

/-- `comp[C(2*n, 2)]-1` -/
def P429167185570092257.Spec : Prop :=
  ∀ n, P429167185570092257.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P5755320758083784934

`lt[-T(n-1,k), 1]-1` with `a(0)=11, a(1)=22`
-/

namespace A183302.P5755320758083784934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [11, 22] fun n f1 =>
  -SequenceMachineLib.triUp f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A183302.P5755320758083784934

namespace A183302

/-- `lt[-T(n-1,k), 1]-1` -/
def P5755320758083784934.Spec : Prop :=
  ∀ n, P5755320758083784934.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P805069164155051277

`round(sqrt(or(1, n)/2)+n)`
-/

namespace A183302.P805069164155051277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((Nat.lor 1 n : ℚ) / 2 : ℝ) + (n : ℝ))

end

end A183302.P805069164155051277

namespace A183302

/-- `round(sqrt(or(1, n)/2)+n)` -/
def P805069164155051277.Spec : Prop :=
  ∀ n, P805069164155051277.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P8503298822279103907

`∑[char[4*C(n, 2)]]+n`
-/

namespace A183302.P8503298822279103907
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose n 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A183302.P8503298822279103907

namespace A183302

/-- `∑[char[4*C(n, 2)]]+n` -/
def P8503298822279103907.Spec : Prop :=
  ∀ n, (P8503298822279103907.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P8417094219625637884

`round(sqrt(cosh(log(n+1)))+n)`
-/

namespace A183302.P8417094219625637884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Real.cosh (Real.log (n + 1 : ℝ))) + (n : ℝ))

end

end A183302.P8417094219625637884

namespace A183302

/-- `round(sqrt(cosh(log(n+1)))+n)` -/
def P8417094219625637884.Spec : Prop :=
  ∀ n, P8417094219625637884.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P14401211928070324888

`comp[n*xor(1, 2*(n-1))]-1`
-/

namespace A183302.P14401211928070324888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.xor 1 (2 * ((n : ℤ) - 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - 1

end

end A183302.P14401211928070324888

namespace A183302

/-- `comp[n*xor(1, 2*(n-1))]-1` -/
def P14401211928070324888.Spec : Prop :=
  ∀ n, P14401211928070324888.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P18260425828784071134

`fp[(n-1)*2*n]+n-1`
-/

namespace A183302.P18260425828784071134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + n : ℤ) - 1

end

end A183302.P18260425828784071134

namespace A183302

/-- `fp[(n-1)*2*n]+n-1` -/
def P18260425828784071134.Spec : Prop :=
  ∀ n, P18260425828784071134.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P7746822538215998114

`fp[∪[2*n+1, n*(n+2)]/2]`
-/

namespace A183302.P7746822538215998114
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A183302.P7746822538215998114

namespace A183302

/-- `fp[∪[2*n+1, n*(n+2)]/2]` -/
def P7746822538215998114.Spec : Prop :=
  ∀ n, (P7746822538215998114.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P1503068593668493661

`comp[A000384(n)]-1`
-/

namespace A183302.P1503068593668493661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - 1

end

end A183302.P1503068593668493661

namespace A183302

/-- `comp[A000384(n)]-1` -/
def P1503068593668493661.Spec : Prop :=
  ∀ n, P1503068593668493661.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P991472531218603923

`∑[A003982(n)]+n`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183302

/-- `∑[A003982(n)]+n` -/
def P991472531218603923.Spec : Prop :=
  ∀ n, P991472531218603923.a n = A183302 (n + 1)

theorem P991472531218603923.correct : P991472531218603923.Spec := by
  intro n
  simp only [A183302, Nat.add_sub_cancel]

end A183302

/-! ## A183302.P14091346408888580624

`A183218(n+1)-1`
-/

namespace A183302.P14091346408888580624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183218 (n + 1) - 1

end

end A183302.P14091346408888580624

namespace A183302

/-- `A183218(n+1)-1` -/
def P14091346408888580624.Spec : Prop :=
  ∀ n, P14091346408888580624.a n = A183302 (n + 1)

end A183302

/-! ## A183302.P7298196777540300776

`eq[0, A132918(n+1)]`
-/

namespace A183302.P7298196777540300776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132918 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183302.P7298196777540300776

namespace A183302

/-- `eq[0, A132918(n+1)]` -/
def P7298196777540300776.Spec : Prop :=
  ∀ n, (P7298196777540300776.a n : ℤ) = A183302 (n + 1)

end A183302

/-! ## A183302.P3272827609343700125

`round(sqrt(A008619(n))+n)`
-/

namespace A183302.P3272827609343700125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A008619 n : ℝ) + (n : ℝ))

end

end A183302.P3272827609343700125

namespace A183302

/-- `round(sqrt(A008619(n))+n)` -/
def P3272827609343700125.Spec : Prop :=
  ∀ n, P3272827609343700125.a n = A183302 (n + 1)

end A183302

/-!
# A183303: Half the number of n X n binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183303, there is no canonical definition to state claims against.
-/

/-! ## A183303.P4144842794958630069

`A183312(∑[4*n]+1)`
-/

namespace A183303.P4144842794958630069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183303.P4144842794958630069

/-! ## A183303.P8379665575416622295

`record[A003982(n)*A183312(n+1)]`
-/

namespace A183303.P8379665575416622295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183303.P8379665575416622295

/-! ## A183303.P10178499823100841272

`record[gcd(A049581(n), A183312(n+1))]`
-/

namespace A183303.P10178499823100841272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A183312 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183303.P10178499823100841272

/-!
# A183304: Half the number of n X 3 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183304, the canonical program `A183304.P15615270095175276069` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183304 has offset 1).

The definition of A183304 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 291 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183304.P2619131290890121250

`ogf((1+2x+x^2)/(1-2x-x^3))`
-/

namespace A183304.P2619131290890121250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -2, 0, -1] n

end

end A183304.P2619131290890121250

namespace A183304

/-- `ogf((1+2x+x^2)/(1-2x-x^3))` -/
def P2619131290890121250.Spec : Prop :=
  ∀ n, P2619131290890121250.a n = A183304 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2619131290890121250.correct : P2619131290890121250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183304, Nat.add_sub_cancel, A183304.P2619131290890121250.a, A183304.P15615270095175276069.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183304

/-! ## A183304.P15615270095175276069

`2*a(n-1)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=9`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183304

/-- `2*a(n-1)+a(n-3)` -/
def P15615270095175276069.Spec : Prop :=
  ∀ n, (P15615270095175276069.a n : ℤ) = A183304 (n + 1)

theorem P15615270095175276069.correct : P15615270095175276069.Spec := by
  intro n
  simp only [A183304, Nat.add_sub_cancel]

end A183304

/-! ## A183304.P9075888646842983910

`A214260(n)+A214260(n+1)`
-/

namespace A183304.P9075888646842983910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214260 n + A214260 (n + 1)

end

end A183304.P9075888646842983910

namespace A183304

/-- `A214260(n)+A214260(n+1)` -/
def P9075888646842983910.Spec : Prop :=
  ∀ n, P9075888646842983910.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9075888646842983910.correct : P9075888646842983910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P9075888646842983910.a, A183304.P15615270095175276069.a] [A214260, A214260.P4849006558465402343.a, A052980, A052980.P17488372593154462851.a]

end A183304

/-! ## A183304.P4125833854298061231

`a(n-1)+a(n-1)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=9`
-/

namespace A183304.P4125833854298061231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 9] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 3))

end

end A183304.P4125833854298061231

namespace A183304

/-- `a(n-1)+a(n-1)+a(n-3)` -/
def P4125833854298061231.Spec : Prop :=
  ∀ n, (P4125833854298061231.a n : ℤ) = A183304 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4125833854298061231.correct : P4125833854298061231.Spec := by
  intro n
  simp only [A183304, Nat.add_sub_cancel, A183304.P4125833854298061231.a, A183304.P15615270095175276069.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183304

/-! ## A183304.P349740309466050461

`A335274(n)+A285184(n)`
-/

namespace A183304.P349740309466050461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 n + A285184 n

end

end A183304.P349740309466050461

namespace A183304

/-- `A335274(n)+A285184(n)` -/
def P349740309466050461.Spec : Prop :=
  ∀ n, P349740309466050461.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P349740309466050461.correct : P349740309466050461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P349740309466050461.a, A183304.P15615270095175276069.a] [A285184, A285184.P6384269116124679049.a, A335274, A335274.P16387569500275717687.a]

end A183304

/-! ## A183304.P4420657668084094416

`A190512(n+1)-A052980(n)`
-/

namespace A183304.P4420657668084094416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190512 (n + 1) - A052980 n

end

end A183304.P4420657668084094416

namespace A183304

/-- `A190512(n+1)-A052980(n)` -/
def P4420657668084094416.Spec : Prop :=
  ∀ n, P4420657668084094416.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4420657668084094416.correct : P4420657668084094416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P4420657668084094416.a, A183304.P15615270095175276069.a] [A052980, A052980.P17488372593154462851.a, A190512, A190512.P2810430431470207677.a]

end A183304

/-! ## A183304.P391400270018522270

`A052980(n+2)-A052980(n)`
-/

namespace A183304.P391400270018522270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052980 (n + 2) - A052980 n

end

end A183304.P391400270018522270

namespace A183304

/-- `A052980(n+2)-A052980(n)` -/
def P391400270018522270.Spec : Prop :=
  ∀ n, P391400270018522270.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P391400270018522270.correct : P391400270018522270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P391400270018522270.a, A183304.P15615270095175276069.a] [A052980, A052980.P17488372593154462851.a]

end A183304

/-! ## A183304.P4905331945774810203

`A190512(n+1)-abs(A110513(n))`
-/

namespace A183304.P4905331945774810203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190512 (n + 1) - |A110513 n|

end

end A183304.P4905331945774810203

namespace A183304

/-- `A190512(n+1)-abs(A110513(n))` -/
def P4905331945774810203.Spec : Prop :=
  ∀ n, P4905331945774810203.a n = A183304 (n + 1)

end A183304

/-! ## A183304.P5073145912132362347

`A190512(n+1)-A190512(A289207(n+1))`
-/

namespace A183304.P5073145912132362347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190512 (n + 1) - A190512 (A289207 (n + 1)).toNat

end

end A183304.P5073145912132362347

namespace A183304

/-- `A190512(n+1)-A190512(A289207(n+1))` -/
def P5073145912132362347.Spec : Prop :=
  ∀ n, P5073145912132362347.a n = A183304 (n + 1)

end A183304

/-! ## A183304.P17466132035122441832

`A335242(n+1)+A335274(n)+A052980(n)`
-/

namespace A183304.P17466132035122441832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335242 (n + 1) + (A335274 n + A052980 n)

end

end A183304.P17466132035122441832

namespace A183304

/-- `A335242(n+1)+A335274(n)+A052980(n)` -/
def P17466132035122441832.Spec : Prop :=
  ∀ n, P17466132035122441832.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17466132035122441832.correct : P17466132035122441832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P17466132035122441832.a, A183304.P15615270095175276069.a] [A052980, A052980.P17488372593154462851.a, A335242, A335242.P13167726634393333400.a, A335274, A335274.P16387569500275717687.a]

end A183304

/-! ## A183304.P16409048570880848483

`A335274(n+1)+A190512(n)-A008998(n)`
-/

namespace A183304.P16409048570880848483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 (n + 1) + (A190512 n - A008998 n)

end

end A183304.P16409048570880848483

namespace A183304

/-- `A335274(n+1)+A190512(n)-A008998(n)` -/
def P16409048570880848483.Spec : Prop :=
  ∀ n, P16409048570880848483.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16409048570880848483.correct : P16409048570880848483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P16409048570880848483.a, A183304.P15615270095175276069.a] [A008998, A008998.P11318023901438216252.a, A190512, A190512.P2810430431470207677.a, A335274, A335274.P16387569500275717687.a, A052980, A052980.P17488372593154462851.a]

end A183304

/-! ## A183304.P13865468758163454498

`A193641(n+1)+A332647(n)-A332491(n)`
-/

namespace A183304.P13865468758163454498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 (n + 1) + (A332647 n - A332491 n)

end

end A183304.P13865468758163454498

namespace A183304

/-- `A193641(n+1)+A332647(n)-A332491(n)` -/
def P13865468758163454498.Spec : Prop :=
  ∀ n, P13865468758163454498.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13865468758163454498.correct : P13865468758163454498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P13865468758163454498.a, A183304.P15615270095175276069.a] [A193641, A193641.P7593706893453398985.a, A332491, A332491.P14381136416238455480.a, A332647, A332647.P17706881803089414025.a]

end A183304

/-! ## A183304.P11799924771054046297

`Δ[abs(Δ[A110513(n)])]`
-/

namespace A183304.P11799924771054046297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110513 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183304.P11799924771054046297

namespace A183304

/-- `Δ[abs(Δ[A110513(n)])]` -/
def P11799924771054046297.Spec : Prop :=
  ∀ n, P11799924771054046297.a n = A183304 (n + 1)

end A183304

/-! ## A183304.P12166812939911974671

`A020708(n)-A285184(n+1)`
-/

namespace A183304.P12166812939911974671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020708 n - A285184 (n + 1)

end

end A183304.P12166812939911974671

namespace A183304

/-- `A020708(n)-A285184(n+1)` -/
def P12166812939911974671.Spec : Prop :=
  ∀ n, P12166812939911974671.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12166812939911974671.correct : P12166812939911974671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P12166812939911974671.a, A183304.P15615270095175276069.a] [A020708, A020708.P5612718762055709544.a, A285184, A285184.P6384269116124679049.a]

end A183304

/-! ## A183304.P10986266889782398350

`A232059(n+1)-A190512(n)`
-/

namespace A183304.P10986266889782398350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232059 (n + 1) - A190512 n

end

end A183304.P10986266889782398350

namespace A183304

/-- `A232059(n+1)-A190512(n)` -/
def P10986266889782398350.Spec : Prop :=
  ∀ n, P10986266889782398350.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10986266889782398350.correct : P10986266889782398350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P10986266889782398350.a, A183304.P15615270095175276069.a] [A190512, A190512.P2810430431470207677.a, A232059, A232059.P2978471775451707155.a, A052980, A052980.P17488372593154462851.a]

end A183304

/-! ## A183304.P10286697121891877823

`Δ[A052980(n)+Δ[A008998(n)]]`
-/

namespace A183304.P10286697121891877823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052980 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183304.P10286697121891877823

namespace A183304

/-- `Δ[A052980(n)+Δ[A008998(n)]]` -/
def P10286697121891877823.Spec : Prop :=
  ∀ n, P10286697121891877823.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10286697121891877823.correct : P10286697121891877823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P10286697121891877823.f2, A183304.P10286697121891877823.f1, A183304.P10286697121891877823.a, A183304.P15615270095175276069.a] [A008998, A008998.P11318023901438216252.a, A052980, A052980.P17488372593154462851.a]

end A183304

/-! ## A183304.P6472118192622476950

`Δ[A052980(n+1)+A052980(n)]`
-/

namespace A183304.P6472118192622476950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052980 (n + 1) + A052980 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183304.P6472118192622476950

namespace A183304

/-- `Δ[A052980(n+1)+A052980(n)]` -/
def P6472118192622476950.Spec : Prop :=
  ∀ n, P6472118192622476950.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6472118192622476950.correct : P6472118192622476950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P6472118192622476950.f1, A183304.P6472118192622476950.a, A183304.P15615270095175276069.a] [A052980, A052980.P17488372593154462851.a]

end A183304

/-! ## A183304.P3015109867521826475

`A008998(n+2)-A285184(n+1)`
-/

namespace A183304.P3015109867521826475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 (n + 2) - A285184 (n + 1)

end

end A183304.P3015109867521826475

namespace A183304

/-- `A008998(n+2)-A285184(n+1)` -/
def P3015109867521826475.Spec : Prop :=
  ∀ n, P3015109867521826475.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3015109867521826475.correct : P3015109867521826475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P3015109867521826475.a, A183304.P15615270095175276069.a] [A008998, A008998.P11318023901438216252.a, A285184, A285184.P6384269116124679049.a]

end A183304

/-! ## A183304.P15756989537069828724

`A332647(n+2)-A193641(n+2)`
-/

namespace A183304.P15756989537069828724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332647 (n + 2) - A193641 (n + 2)

end

end A183304.P15756989537069828724

namespace A183304

/-- `A332647(n+2)-A193641(n+2)` -/
def P15756989537069828724.Spec : Prop :=
  ∀ n, P15756989537069828724.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15756989537069828724.correct : P15756989537069828724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P15756989537069828724.a, A183304.P15615270095175276069.a] [A193641, A193641.P7593706893453398985.a, A332647, A332647.P17706881803089414025.a]

end A183304

/-! ## A183304.P18004896540702016324

`A193641(n+2)-A335242(n+2)`
-/

namespace A183304.P18004896540702016324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 (n + 2) - A335242 (n + 2)

end

end A183304.P18004896540702016324

namespace A183304

/-- `A193641(n+2)-A335242(n+2)` -/
def P18004896540702016324.Spec : Prop :=
  ∀ n, P18004896540702016324.a n = A183304 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18004896540702016324.correct : P18004896540702016324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183304] [A183304.P18004896540702016324.a, A183304.P15615270095175276069.a] [A193641, A193641.P7593706893453398985.a, A335242, A335242.P13167726634393333400.a]

end A183304

/-!
# A183305: Half the number of nX4 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183305, the canonical program `A183305.P17336138826295589625` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183305 has offset 1).

The definition of A183305 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 199 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183305.P17336138826295589625

`ogf((2-4x+x^2-6x^3+9x^4+5x^5-22x^6+54x^7-41x^8-14x^9+25x^10-17x^11+11x^12-4x^13+x^14)/(1-5x+6x^2-x^3-x^4+9x^5-4x^6-x^7-28x^8+16x^9+3x^10-2x^11+6x^12-2x^13+x^14))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183305

/-- `ogf((2-4x+x^2-6x^3+9x^4+5x^5-22x^6+54x^7-41x^8-14x^9+25x^10-17x^11+11x^12-4x^13+x^14)/(1-5x+6x^2-x^3-x^4+9x^5-4x^6-x^7-28x^8+16x^9+3x^10-2x^11+6x^12-2x^13+x^14))` -/
def P17336138826295589625.Spec : Prop :=
  ∀ n, P17336138826295589625.a n = A183305 (n + 1)

theorem P17336138826295589625.correct : P17336138826295589625.Spec := by
  intro n
  simp only [A183305, Nat.add_sub_cancel]

end A183305

/-! ## A183305.P15106129669541619070

`A183312(A145018(n+4))`
-/

namespace A183305.P15106129669541619070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A145018 (n + 4)).toNat

end

end A183305.P15106129669541619070

namespace A183305

/-- `A183312(A145018(n+4))` -/
def P15106129669541619070.Spec : Prop :=
  ∀ n, P15106129669541619070.a n = A183305 (n + 1)

end A183305

/-! ## A183305.P11063092577689871306

`A183312(A141214(n+1))`
-/

namespace A183305.P11063092577689871306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A141214 (n + 1)).toNat

end

end A183305.P11063092577689871306

namespace A183305

/-- `A183312(A141214(n+1))` -/
def P11063092577689871306.Spec : Prop :=
  ∀ n, P11063092577689871306.a n = A183305 (n + 1)

end A183305

/-!
# A183306: Half the number of nX5 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183306, there is no canonical definition to state claims against.
-/

/-! ## A183306.P14577788793508332925

`A183312(A000217(n+4)+5)`
-/

namespace A183306.P14577788793508332925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A000217 (n + 4) + 5).toNat

end

end A183306.P14577788793508332925

/-! ## A183306.P2719692674319686374

`A183312(A374005(n+1))`
-/

namespace A183306.P2719692674319686374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A374005 (n + 1)).toNat

end

end A183306.P2719692674319686374

/-!
# A183307: Half the number of nX6 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183307, there is no canonical definition to state claims against.
-/

/-! ## A183307.P2488564434681645472

`A183312(A167487(n+4)-1)`
-/

namespace A183307.P2488564434681645472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A167487 (n + 4) - 1).toNat

end

end A183307.P2488564434681645472

/-! ## A183307.P16284982017398302896

`A183312(A374007(n+1))`
-/

namespace A183307.P16284982017398302896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A374007 (n + 1)).toNat

end

end A183307.P16284982017398302896

/-!
# A183308: Half the number of nX7 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183308, there is no canonical definition to state claims against.
-/

/-! ## A183308.P453576354803682366

`A183312(A167487(n+5))`
-/

namespace A183308.P453576354803682366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A167487 (n + 5)).toNat

end

end A183308.P453576354803682366

/-! ## A183308.P16138055421507622690

`A183312(A374008(n+1))`
-/

namespace A183308.P16138055421507622690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A374008 (n + 1)).toNat

end

end A183308.P16138055421507622690

/-!
# A183309: Half the number of nX8 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183309, there is no canonical definition to state claims against.
-/

/-! ## A183309.P4758701203012954851

`A183312(eq[13, A066657(n)])`
-/

namespace A183309.P4758701203012954851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A183309.P4758701203012954851

/-! ## A183309.P17968702171071361229

`A183312(A374009(n+1))`
-/

namespace A183309.P17968702171071361229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A374009 (n + 1)).toNat

end

end A183309.P17968702171071361229

/-!
# A183310: Half the number of nX9 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183310, there is no canonical definition to state claims against.
-/

/-! ## A183310.P13553442372130697911

`A183312(eq[17, A066657(n)])`
-/

namespace A183310.P13553442372130697911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A183310.P13553442372130697911

/-! ## A183310.P1336313000150993003

`A183312(A374010(n+1))`
-/

namespace A183310.P1336313000150993003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A374010 (n + 1)).toNat

end

end A183310.P1336313000150993003

/-!
# A183311: Half the number of n X 10 binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183311, there is no canonical definition to state claims against.
-/

/-! ## A183311.P9937103021185929505

`A183312(A000217(n+9)+10)`
-/

namespace A183311.P9937103021185929505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A000217 (n + 9) + 10).toNat

end

end A183311.P9937103021185929505

/-! ## A183311.P14037156170253813639

`A183312(A374011(n+1))`
-/

namespace A183311.P14037156170253813639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183312 (A374011 (n + 1)).toNat

end

end A183311.P14037156170253813639

/-!
# A183312: T(n,k) = Half the number of n X k binary arrays with no element equal to a strict majority of its horizontal and vertical neighbors.

The programs for A183312, there is no canonical definition to state claims against.
-/

/-! ## A183312.P9668765278593000828

`A329534(A206692(n+1)+1)`
-/

namespace A183312.P9668765278593000828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329534 (A206692 (n + 1) + 1).toNat

end

end A183312.P9668765278593000828

/-! ## A183312.P1729241554197807703

`A297776(A271619(n))+A185651(n)`
-/

namespace A183312.P1729241554197807703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297776 (A271619 n).toNat + A185651 n

end

end A183312.P1729241554197807703

/-! ## A183312.P10478283948700770020

`A156580(n+1)+A046810(A187940(n+1))`
-/

namespace A183312.P10478283948700770020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156580 (n + 1) + A046810 (A187940 (n + 1)).toNat

end

end A183312.P10478283948700770020

/-! ## A183312.P10635415327842042789

`A050446(n)+∑{p}[A050970(n+1), ceil(n/#)]`
-/

namespace A183312.P10635415327842042789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050970 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050446 n + ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ⌈(n : ℚ) / (p : ℚ)⌉

end

end A183312.P10635415327842042789

/-! ## A183312.P13089065690397623995

`A001221(A276058(n)!)+A007318(n)`
-/

namespace A183312.P13089065690397623995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.factorial (A276058 n).toNat) + A007318 n

end

end A183312.P13089065690397623995

/-!
# A183313: Number of n X n binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183313, there is no canonical definition to state claims against.
-/

/-! ## A183313.P11889638976901103941

`A183322(∑[4*n]+1)`
-/

namespace A183313.P11889638976901103941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183313.P11889638976901103941

/-! ## A183313.P7288086767898771115

`record[A003982(n)*A183322(n+1)]`
-/

namespace A183313.P7288086767898771115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183322 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183313.P7288086767898771115

/-! ## A183313.P17390134107345967718

`record[gcd(A114327(n), A183322(n+1))]`
-/

namespace A183313.P17390134107345967718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A183322 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183313.P17390134107345967718

/-! ## A183313.P12604190644916253114

`record[root(A183322(n+1), A089913(n+1))]`
-/

namespace A183313.P12604190644916253114
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183322 (n + 1) : ℝ) ^ (1 / (A089913 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183313.P12604190644916253114

/-!
# A183314: Number of n X 2 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183314, the canonical program `A183314.P12405961073867495211` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183314 has offset 1).

The definition of A183314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 310 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183314.P15857631380413680772

`ogf((3+3x-2x^2-x^3)/(1-x-3x^2+x^3+x^4))`
-/

namespace A183314.P15857631380413680772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 3, -2, -1] [1, -1, -3, 1, 1] n

end

end A183314.P15857631380413680772

namespace A183314

/-- `ogf((3+3x-2x^2-x^3)/(1-x-3x^2+x^3+x^4))` -/
def P15857631380413680772.Spec : Prop :=
  ∀ n, P15857631380413680772.a n = A183314 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15857631380413680772.correct : P15857631380413680772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183314, Nat.add_sub_cancel, A183314.P15857631380413680772.a, A183314.P12405961073867495211.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183314

/-! ## A183314.P12405961073867495211

`a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` with `a(0)=3, a(1)=6, a(2)=13, a(3)=27`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183314

/-- `a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` -/
def P12405961073867495211.Spec : Prop :=
  ∀ n, P12405961073867495211.a n = A183314 (n + 1)

theorem P12405961073867495211.correct : P12405961073867495211.Spec := by
  intro n
  simp only [A183314, Nat.add_sub_cancel]

end A183314

/-! ## A183314.P8372277467665765497

`A131246(1+n)`
-/

namespace A183314.P8372277467665765497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131246 (1 + n)

end

end A183314.P8372277467665765497

namespace A183314

/-- `A131246(1+n)` -/
def P8372277467665765497.Spec : Prop :=
  ∀ n, P8372277467665765497.a n = A183314 (n + 1)

end A183314

/-! ## A183314.P1861406804850443768

`record[A131246(abs(1-n))]`
-/

namespace A183314.P1861406804850443768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131246 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183314.P1861406804850443768

namespace A183314

/-- `record[A131246(abs(1-n))]` -/
def P1861406804850443768.Spec : Prop :=
  ∀ n, P1861406804850443768.a n = A183314 (n + 1)

end A183314

/-! ## A183314.P4701559874985590600

`A289846(1+n)+A289846(n)`
-/

namespace A183314.P4701559874985590600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (1 + n) + A289846 n

end

end A183314.P4701559874985590600

namespace A183314

/-- `A289846(1+n)+A289846(n)` -/
def P4701559874985590600.Spec : Prop :=
  ∀ n, P4701559874985590600.a n = A183314 (n + 1)

end A183314

/-! ## A183314.P17471707058421507648

`A131322(n+2)+A112576(n)`
-/

namespace A183314.P17471707058421507648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131322 (n + 2) + A112576 n

end

end A183314.P17471707058421507648

namespace A183314

/-- `A131322(n+2)+A112576(n)` -/
def P17471707058421507648.Spec : Prop :=
  ∀ n, P17471707058421507648.a n = A183314 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17471707058421507648.correct : P17471707058421507648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183314] [A183314.P17471707058421507648.a, A183314.P12405961073867495211.a] [A112576, A112576.P9656253935790537593.a, A131322, A131322.P6891094143285642336.a]

end A183314

/-! ## A183314.P16555798319445334978

`abs(Δ[A033999(n)*A289846(n)])`
-/

namespace A183314.P16555798319445334978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A289846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A183314.P16555798319445334978

namespace A183314

/-- `abs(Δ[A033999(n)*A289846(n)])` -/
def P16555798319445334978.Spec : Prop :=
  ∀ n, P16555798319445334978.a n = A183314 (n + 1)

end A183314

/-! ## A183314.P10423337881003298712

`A112576(n+3)-Δ[A112576(n)]`
-/

namespace A183314.P10423337881003298712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 (n + 3) - (f1 (n + 1) - f1 n)

end

end A183314.P10423337881003298712

namespace A183314

/-- `A112576(n+3)-Δ[A112576(n)]` -/
def P10423337881003298712.Spec : Prop :=
  ∀ n, P10423337881003298712.a n = A183314 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10423337881003298712.correct : P10423337881003298712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183314] [A183314.P10423337881003298712.f1, A183314.P10423337881003298712.a, A183314.P12405961073867495211.a] [A112576, A112576.P9656253935790537593.a]

end A183314

/-! ## A183314.P10035573576871987172

`A192422(n+2)+A192232(n+3)`
-/

namespace A183314.P10035573576871987172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192422 (n + 2) + A192232 (n + 3)

end

end A183314.P10035573576871987172

namespace A183314

/-- `A192422(n+2)+A192232(n+3)` -/
def P10035573576871987172.Spec : Prop :=
  ∀ n, P10035573576871987172.a n = A183314 (n + 1)

end A183314

/-! ## A183314.P14138444954082178310

`A112576(n+3)+A112576(n)-A112576(n+1)`
-/

namespace A183314.P14138444954082178310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 (n + 3) + (A112576 n - A112576 (n + 1))

end

end A183314.P14138444954082178310

namespace A183314

/-- `A112576(n+3)+A112576(n)-A112576(n+1)` -/
def P14138444954082178310.Spec : Prop :=
  ∀ n, P14138444954082178310.a n = A183314 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14138444954082178310.correct : P14138444954082178310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183314] [A183314.P14138444954082178310.a, A183314.P12405961073867495211.a] [A112576, A112576.P9656253935790537593.a]

end A183314

/-! ## A183314.P11632047441690833644

`record[A131935(n+2)%A131935(n+1)]`
-/

namespace A183314.P11632047441690833644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131935 (n + 2)) (A131935 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183314.P11632047441690833644

namespace A183314

/-- `record[A131935(n+2)%A131935(n+1)]` -/
def P11632047441690833644.Spec : Prop :=
  ∀ n, P11632047441690833644.a n = A183314 (n + 1)

end A183314

/-!
# A183315: Number of n X 3 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183315, the canonical program `A183315.P18011826919843969516` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183315 has offset 1).

The definition of A183315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183315.P18011826919843969516

`ogf((5+8x-15x^2-21x^3+10x^4+13x^5-x^7)/(1-x-9x^2+3x^3+21x^4-x^5-13x^6-x^7+x^8))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183315

/-- `ogf((5+8x-15x^2-21x^3+10x^4+13x^5-x^7)/(1-x-9x^2+3x^3+21x^4-x^5-13x^6-x^7+x^8))` -/
def P18011826919843969516.Spec : Prop :=
  ∀ n, P18011826919843969516.a n = A183315 (n + 1)

theorem P18011826919843969516.correct : P18011826919843969516.Spec := by
  intro n
  simp only [A183315, Nat.add_sub_cancel]

end A183315

/-! ## A183315.P10186648416489063001

`A183322(∑[n+2]+4)`
-/

namespace A183315.P10186648416489063001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183315.P10186648416489063001

namespace A183315

/-- `A183322(∑[n+2]+4)` -/
def P10186648416489063001.Spec : Prop :=
  ∀ n, P10186648416489063001.a n = A183315 (n + 1)

end A183315

/-!
# A183316: Number of nX4 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183316, there is no canonical definition to state claims against.
-/

/-! ## A183316.P6552753055378491956

`A183322(A374004(n+1))`
-/

namespace A183316.P6552753055378491956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A374004 (n + 1)).toNat

end

end A183316.P6552753055378491956

/-! ## A183316.P8094489676138397279

`A183322(A141214(n+1))`
-/

namespace A183316.P8094489676138397279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A141214 (n + 1)).toNat

end

end A183316.P8094489676138397279

/-!
# A183317: Number of nX5 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183317, there is no canonical definition to state claims against.
-/

/-! ## A183317.P8826583316171233182

`A183322(A374005(n+1))`
-/

namespace A183317.P8826583316171233182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A374005 (n + 1)).toNat

end

end A183317.P8826583316171233182

/-!
# A183318: Number of nX6 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183318, there is no canonical definition to state claims against.
-/

/-! ## A183318.P9011445773385481455

`A183322(A374007(n+1))`
-/

namespace A183318.P9011445773385481455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A374007 (n + 1)).toNat

end

end A183318.P9011445773385481455

/-!
# A183319: Number of n X 7 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183319, there is no canonical definition to state claims against.
-/

/-! ## A183319.P2697318627830540724

`A183322(A374008(n+1))`
-/

namespace A183319.P2697318627830540724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A374008 (n + 1)).toNat

end

end A183319.P2697318627830540724

/-!
# A183320: Number of nX8 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183320, there is no canonical definition to state claims against.
-/

/-! ## A183320.P17215121040603668936

`A183322(A374009(n+1))`
-/

namespace A183320.P17215121040603668936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A374009 (n + 1)).toNat

end

end A183320.P17215121040603668936

/-!
# A183321: Number of nX9 binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183321, there is no canonical definition to state claims against.
-/

/-! ## A183321.P8931778524162564095

`A183322(A374010(n+1))`
-/

namespace A183321.P8931778524162564095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (A374010 (n + 1)).toNat

end

end A183321.P8931778524162564095

/-!
# A183322: T(n,k) is the number of n X k binary arrays with an element zero only if there are an even number of ones to its left and an even number of ones above it.

The programs for A183322, there is no canonical definition to state claims against.
-/

/-! ## A183322.P3751744442658512982

`A111660(2*A295918(n+1))`
-/

namespace A183322.P3751744442658512982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (2 * A295918 (n + 1)).toNat

end

end A183322.P3751744442658512982

/-! ## A183322.P11221548548000273338

`A219741(n+1)-A016341(A168551(n))`
-/

namespace A183322.P11221548548000273338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (n + 1) - A016341 (A168551 n).toNat

end

end A183322.P11221548548000273338

/-! ## A183322.P2355490740620020658

`A204562(A235660(n+1))-1-char[A030665(n+1)]`
-/

namespace A183322.P2355490740620020658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030665 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204562 (A235660 (n + 1)).toNat - 1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A183322.P2355490740620020658

/-! ## A183322.P11062718174839024353

`A204562(A235660(n+1))-1-char[A046691(3*n)]`
-/

namespace A183322.P11062718174839024353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046691 (3 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204562 (A235660 (n + 1)).toNat - 1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A183322.P11062718174839024353

/-! ## A183322.P9980489147604907712

`A204562(A235660(n+1))-1-char[A184284(3*n+4)]`
-/

namespace A183322.P9980489147604907712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184284 (3 * n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204562 (A235660 (n + 1)).toNat - 1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A183322.P9980489147604907712

/-!
# A183323: Number of n X n binary arrays with each 1 adjacent to exactly two other 1s.

The programs for A183323, there is no canonical definition to state claims against.
-/

/-! ## A183323.P7745556532934215526

`A183328(∑[4*n]+1)`
-/

namespace A183323.P7745556532934215526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183328 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183323.P7745556532934215526

/-! ## A183323.P9644970041670581582

`record[gcd(A114327(n), A183328(n+1))]`
-/

namespace A183323.P9644970041670581582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A183328 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183323.P9644970041670581582

/-!
# A183324: Number of nX3 binary arrays with each 1 adjacent to exactly two other 1s.

The programs for A183324, the canonical program `A183324.P6500009440408032523` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183324 has offset 1).

The definition of A183324 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 364 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183324.P7014912000924778806

`2*a(n-1)-a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=10`
-/

namespace A183324.P7014912000924778806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 6, 10] fun n a =>
  2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) - a (n - 4)

end

end A183324.P7014912000924778806

namespace A183324

/-- `2*a(n-1)-a(n-2)+2*a(n-3)-a(n-4)` -/
def P7014912000924778806.Spec : Prop :=
  ∀ n, P7014912000924778806.a n = A183324 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7014912000924778806.correct : P7014912000924778806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183324] [A183324.P7014912000924778806.a, A183324.P6500009440408032523.a] [A288380, A288380.P11868395335621616048.a]

end A183324

/-! ## A183324.P18063270973526949688

`ogf((1+x+x^2-x^3)/(1-2x+x^2-2x^3+x^4))`
-/

namespace A183324.P18063270973526949688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, -1] [1, -2, 1, -2, 1] n

end

end A183324.P18063270973526949688

namespace A183324

/-- `ogf((1+x+x^2-x^3)/(1-2x+x^2-2x^3+x^4))` -/
def P18063270973526949688.Spec : Prop :=
  ∀ n, P18063270973526949688.a n = A183324 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P18063270973526949688.correct : P18063270973526949688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183324, Nat.add_sub_cancel, A183324.P18063270973526949688.a, A183324.P6500009440408032523.a, A288380, A288380.P11868395335621616048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1, 1, -1] [1, -2, 1, -2, 1] [1, -3, 3, -3, 3, -1] [1, -5, 10, -14, 19, -19, 14, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A183324

/-! ## A183324.P6500009440408032523

`A288380(n)-1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183324

/-- `A288380(n)-1` -/
def P6500009440408032523.Spec : Prop :=
  ∀ n, P6500009440408032523.a n = A183324 (n + 1)

theorem P6500009440408032523.correct : P6500009440408032523.Spec := by
  intro n
  simp only [A183324, Nat.add_sub_cancel]

end A183324

/-! ## A183324.P9848559047772368005

`A118870(n)+A100048(n)`
-/

namespace A183324.P9848559047772368005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n + A100048 n

end

end A183324.P9848559047772368005

namespace A183324

/-- `A118870(n)+A100048(n)` -/
def P9848559047772368005.Spec : Prop :=
  ∀ n, P9848559047772368005.a n = A183324 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9848559047772368005.correct : P9848559047772368005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183324] [A183324.P9848559047772368005.a, A183324.P6500009440408032523.a] [A100048, A100048.P13956110710116001576.a, A118870, A118870.P5488737142856365502.a, A288380, A288380.P11868395335621616048.a]

end A183324

/-! ## A183324.P3592585973099858128

`A367400(n)+A112575(n)`
-/

namespace A183324.P3592585973099858128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367400 n + A112575 n

end

end A183324.P3592585973099858128

namespace A183324

/-- `A367400(n)+A112575(n)` -/
def P3592585973099858128.Spec : Prop :=
  ∀ n, P3592585973099858128.a n = A183324 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3592585973099858128.correct : P3592585973099858128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183324] [A183324.P3592585973099858128.a, A183324.P6500009440408032523.a] [A112575, A112575.P15248625132262373415.a, A288380, A288380.P11868395335621616048.a, A367400, A367400.P12110256212531602540.a]

end A183324

/-! ## A183324.P4392688891028232328

`A033305(n+1)+record[A033305(n)]`
-/

namespace A183324.P4392688891028232328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183324.P4392688891028232328

namespace A183324

/-- `A033305(n+1)+record[A033305(n)]` -/
def P4392688891028232328.Spec : Prop :=
  ∀ n, P4392688891028232328.a n = A183324 (n + 1)

end A183324

/-! ## A183324.P15183288771405051334

`A033305(n+1)+A033305(n+2)`
-/

namespace A183324.P15183288771405051334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + A033305 (n + 2)

end

end A183324.P15183288771405051334

namespace A183324

/-- `A033305(n+1)+A033305(n+2)` -/
def P15183288771405051334.Spec : Prop :=
  ∀ n, P15183288771405051334.a n = A183324 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15183288771405051334.correct : P15183288771405051334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183324] [A183324.P15183288771405051334.a, A183324.P6500009440408032523.a] [A033305, A033305.P874355326494320662.a, A288380, A288380.P11868395335621616048.a]

end A183324

/-! ## A183324.P18446292359366108524

`A100048(n+3)-a(n-1)` with `a(0)=1`
-/

namespace A183324.P18446292359366108524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A100048 (n + 3) - a (n - 1)

end

end A183324.P18446292359366108524

namespace A183324

/-- `A100048(n+3)-a(n-1)` -/
def P18446292359366108524.Spec : Prop :=
  ∀ n, P18446292359366108524.a n = A183324 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18446292359366108524.correct : P18446292359366108524.Spec := by
  sequence_tactic Tactics.window7_closers_references [A183324] [A183324.P18446292359366108524.a, A183324.P6500009440408032523.a] [A100048, A100048.P13956110710116001576.a, A288380, A288380.P11868395335621616048.a]

end A183324

/-! ## A183324.P12682532093557838416

`A112575(n)+Δ[A118870(n)]`
-/

namespace A183324.P12682532093557838416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 n + (f1 (n + 1) - f1 n)

end

end A183324.P12682532093557838416

namespace A183324

/-- `A112575(n)+Δ[A118870(n)]` -/
def P12682532093557838416.Spec : Prop :=
  ∀ n, P12682532093557838416.a n = A183324 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12682532093557838416.correct : P12682532093557838416.Spec := by
  sequence_tactic Tactics.window7_closers_references [A183324] [A183324.P12682532093557838416.f1, A183324.P12682532093557838416.a, A183324.P6500009440408032523.a] [A112575, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a, A288380, A288380.P11868395335621616048.a]

end A183324

/-! ## A183324.P14401628401988393316

`A118870(n+1)+A112575(n)-A118870(n)`
-/

namespace A183324.P14401628401988393316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118870 (n + 1) + (A112575 n - A118870 n)

end

end A183324.P14401628401988393316

namespace A183324

/-- `A118870(n+1)+A112575(n)-A118870(n)` -/
def P14401628401988393316.Spec : Prop :=
  ∀ n, P14401628401988393316.a n = A183324 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14401628401988393316.correct : P14401628401988393316.Spec := by
  sequence_tactic Tactics.window7_closers_references [A183324] [A183324.P14401628401988393316.a, A183324.P6500009440408032523.a] [A112575, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a, A288380, A288380.P11868395335621616048.a]

end A183324

/-! ## A183324.P8980172375311560218

`Δ[A112575(n+2)]`
-/

namespace A183324.P8980172375311560218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183324.P8980172375311560218

namespace A183324

/-- `Δ[A112575(n+2)]` -/
def P8980172375311560218.Spec : Prop :=
  ∀ n, P8980172375311560218.a n = A183324 (n + 1)

end A183324

/-! ## A183324.P3324891807791030673

`A112575(n+3)-A112575(n+2)`
-/

namespace A183324.P3324891807791030673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 (n + 3) - A112575 (n + 2)

end

end A183324.P3324891807791030673

namespace A183324

/-- `A112575(n+3)-A112575(n+2)` -/
def P3324891807791030673.Spec : Prop :=
  ∀ n, P3324891807791030673.a n = A183324 (n + 1)

end A183324

/-! ## A183324.P14377398866935214874

`Δ[Δ[A367400(n+1)]]`
-/

namespace A183324.P14377398866935214874
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367400 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183324.P14377398866935214874

namespace A183324

/-- `Δ[Δ[A367400(n+1)]]` -/
def P14377398866935214874.Spec : Prop :=
  ∀ n, P14377398866935214874.a n = A183324 (n + 1)

end A183324

/-!
# A183325: Number of n X 4 binary arrays with each 1 adjacent to exactly two other 1s.

The programs for A183325, the canonical program `A183325.P15421536918803448799` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183325 has offset 1).

The definition of A183325 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183325.P15421536918803448799

`ogf((1+x+3x^3+3x^4-5x^5-8x^6-3x^7)/(1-3x+2x^2-2x^3-2x^5+5x^7+3x^8))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183325

/-- `ogf((1+x+3x^3+3x^4-5x^5-8x^6-3x^7)/(1-3x+2x^2-2x^3-2x^5+5x^7+3x^8))` -/
def P15421536918803448799.Spec : Prop :=
  ∀ n, P15421536918803448799.a n = A183325 (n + 1)

theorem P15421536918803448799.correct : P15421536918803448799.Spec := by
  intro n
  simp only [A183325, Nat.add_sub_cancel]

end A183325

/-! ## A183325.P11006120834104000569

`A183328(∑[n+3]+7)`
-/

namespace A183325.P11006120834104000569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183328 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183325.P11006120834104000569

namespace A183325

/-- `A183328(∑[n+3]+7)` -/
def P11006120834104000569.Spec : Prop :=
  ∀ n, P11006120834104000569.a n = A183325 (n + 1)

end A183325

/-!
# A183326: Number of n X 5 binary arrays with each 1 adjacent to exactly two other 1s.

The programs for A183326, there is no canonical definition to state claims against.
-/

/-! ## A183326.P5724087518629342649

`A183328(A167499(n+3))`
-/

namespace A183326.P5724087518629342649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183328 (A167499 (n + 3)).toNat

end

end A183326.P5724087518629342649

/-! ## A183326.P11116325610241282759

`A183328(∑[n+5]+6)`
-/

namespace A183326.P11116325610241282759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183328 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A183326.P11116325610241282759

/-!
# A183327: Number of n X 6 binary arrays with each 1 adjacent to exactly two other 1's.

The programs for A183327, there is no canonical definition to state claims against.
-/

/-! ## A183327.P445902267420598165

`A183328(A167614(n+4)+3)`
-/

namespace A183327.P445902267420598165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183328 (A167614 (n + 4) + 3).toNat

end

end A183327.P445902267420598165

/-! ## A183327.P10834017426783987385

`A183328(A374007(n+1))`
-/

namespace A183327.P10834017426783987385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183328 (A374007 (n + 1)).toNat

end

end A183327.P10834017426783987385

/-!
# A183328: T(n,k)=Number of nXk binary arrays with each 1 adjacent to exactly two other 1s.

The programs for A183328, there is no canonical definition to state claims against.
-/

/-! ## A183328.P16135336711001843330

`A048766(or(A066094(n), A181543(n)))`
-/

namespace A183328.P16135336711001843330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (Int.lor (A066094 n) (A181543 n)).toNat

end

end A183328.P16135336711001843330

/-! ## A183328.P5359937873725845077

`A020753(floor(A099759(n)/A156184(n)))`
-/

namespace A183328.P5359937873725845077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020753 ⌊(A099759 n : ℚ) / (A156184 n : ℚ)⌋.toNat

end

end A183328.P5359937873725845077

/-! ## A183328.P14070535529428028095

`A108582(A157154(n))`
-/

namespace A183328.P14070535529428028095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108582 (A157154 n).toNat

end

end A183328.P14070535529428028095

/-! ## A183328.P7095353135773350479

`A082429(A395243(n))`
-/

namespace A183328.P7095353135773350479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082429 (A395243 n).toNat

end

end A183328.P7095353135773350479

/-! ## A183328.P15035210696278560496

`A332502(A157169(n))`
-/

namespace A183328.P15035210696278560496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332502 (A157169 n).toNat

end

end A183328.P15035210696278560496

/-!
# A183329: Number of n X n binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183329, there is no canonical definition to state claims against.
-/

/-! ## A183329.P15293737682521481314

`A183335(∑[4*n]+1)`
-/

namespace A183329.P15293737682521481314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183329.P15293737682521481314

/-! ## A183329.P18362171440279845348

`record[A183335(Δ[A079824(n+1)])]`
-/

namespace A183329.P18362171440279845348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183329.P18362171440279845348

/-! ## A183329.P3812658050659589466

`record[A003982(n)*A183335(n+1)]`
-/

namespace A183329.P3812658050659589466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183329.P3812658050659589466

/-!
# A183330: Number of n X 2 binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183330, the canonical program `A183330.P3265567082962498922` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183330 has offset 1).

The definition of A183330 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 313 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183330.P10711577737811329887

`ogf((1+6x+x^2-2x^3)/(1-x-2x^2-x^3+x^4))`
-/

namespace A183330.P10711577737811329887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 1, -2] [1, -1, -2, -1, 1] n

end

end A183330.P10711577737811329887

namespace A183330

/-- `ogf((1+6x+x^2-2x^3)/(1-x-2x^2-x^3+x^4))` -/
def P10711577737811329887.Spec : Prop :=
  ∀ n, P10711577737811329887.a n = A183330 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10711577737811329887.correct : P10711577737811329887.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183330, Nat.add_sub_cancel, A183330.P10711577737811329887.a, A183330.P3265567082962498922.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183330

/-! ## A183330.P9472531818369697275

`a(n-1)+2*a(n-2)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=7, a(2)=10, a(3)=23`
-/

namespace A183330.P9472531818369697275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 10, 23] fun n a =>
  a (n - 1) + 2 * a (n - 2) + a (n - 3) - a (n - 4)

end

end A183330.P9472531818369697275

namespace A183330

/-- `a(n-1)+2*a(n-2)+a(n-3)-a(n-4)` -/
def P9472531818369697275.Spec : Prop :=
  ∀ n, P9472531818369697275.a n = A183330 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9472531818369697275.correct : P9472531818369697275.Spec := by
  intro n
  simp only [A183330, Nat.add_sub_cancel, A183330.P9472531818369697275.a, A183330.P3265567082962498922.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183330

/-! ## A183330.P3265567082962498922

`a(n-1)+2*a(n-2)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=7, a(2)=10, a(3)=23`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183330

/-- `a(n-1)+2*a(n-2)+a(n-3)-a(n-4)` -/
def P3265567082962498922.Spec : Prop :=
  ∀ n, P3265567082962498922.a n = A183330 (n + 1)

theorem P3265567082962498922.correct : P3265567082962498922.Spec := by
  intro n
  simp only [A183330, Nat.add_sub_cancel]

end A183330

/-! ## A183330.P10545832347576504112

`A119749(n+2)+Δ[A119749(n+1)]`
-/

namespace A183330.P10545832347576504112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119749 (n + 2) + (f1 (n + 1) - f1 n)

end

end A183330.P10545832347576504112

namespace A183330

/-- `A119749(n+2)+Δ[A119749(n+1)]` -/
def P10545832347576504112.Spec : Prop :=
  ∀ n, P10545832347576504112.a n = A183330 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10545832347576504112.correct : P10545832347576504112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183330] [A183330.P10545832347576504112.f1, A183330.P10545832347576504112.a, A183330.P3265567082962498922.a] [A119749, A119749.P16630134230883218259.a]

end A183330

/-! ## A183330.P7513201046445187788

`Δ[Δ[A105309(n+2)]]`
-/

namespace A183330.P7513201046445187788
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105309 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183330.P7513201046445187788

namespace A183330

/-- `Δ[Δ[A105309(n+2)]]` -/
def P7513201046445187788.Spec : Prop :=
  ∀ n, P7513201046445187788.a n = A183330 (n + 1)

end A183330

/-! ## A183330.P15715511089546824309

`Δ[Δ[A240513(n+2)]]`
-/

namespace A183330.P15715511089546824309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240513 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183330.P15715511089546824309

namespace A183330

/-- `Δ[Δ[A240513(n+2)]]` -/
def P15715511089546824309.Spec : Prop :=
  ∀ n, P15715511089546824309.a n = A183330 (n + 1)

end A183330

/-! ## A183330.P18252710951824883228

`Δ[Δ[A301658(n+2)]]`
-/

namespace A183330.P18252710951824883228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301658 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183330.P18252710951824883228

namespace A183330

/-- `Δ[Δ[A301658(n+2)]]` -/
def P18252710951824883228.Spec : Prop :=
  ∀ n, P18252710951824883228.a n = A183330 (n + 1)

end A183330

/-! ## A183330.P13511659703917201578

`(A240513(n+2)+A240513(n+4))%A240513(n+3)`
-/

namespace A183330.P13511659703917201578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A240513 (n + 2) + A240513 (n + 4)) (A240513 (n + 3))

end

end A183330.P13511659703917201578

namespace A183330

/-- `(A240513(n+2)+A240513(n+4))%A240513(n+3)` -/
def P13511659703917201578.Spec : Prop :=
  ∀ n, P13511659703917201578.a n = A183330 (n + 1)

end A183330

/-!
# A183331: Number of n X 3 binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183331, the canonical program `A183331.P6312198515374552391` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183331 has offset 1).

The definition of A183331 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 225 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183331.P6312198515374552391

`ogf((2+6x+4x^2-2x^3+6x^4-8x^6-4x^7)/(1-2x-x^2-3x^3-x^5-3x^6+x^7+3x^8+x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183331

/-- `ogf((2+6x+4x^2-2x^3+6x^4-8x^6-4x^7)/(1-2x-x^2-3x^3-x^5-3x^6+x^7+3x^8+x^9))` -/
def P6312198515374552391.Spec : Prop :=
  ∀ n, P6312198515374552391.a n = A183331 (n + 1)

theorem P6312198515374552391.correct : P6312198515374552391.Spec := by
  intro n
  simp only [A183331, Nat.add_sub_cancel]

end A183331

/-! ## A183331.P6991993156562560902

`A183335(∑[n+2]+4)`
-/

namespace A183331.P6991993156562560902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183331.P6991993156562560902

namespace A183331

/-- `A183335(∑[n+2]+4)` -/
def P6991993156562560902.Spec : Prop :=
  ∀ n, P6991993156562560902.a n = A183331 (n + 1)

end A183331

/-!
# A183332: Number of n X 4 binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183332, there is no canonical definition to state claims against.
-/

/-! ## A183332.P14692152193256282005

`A183335(A145018(n+4))`
-/

namespace A183332.P14692152193256282005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (A145018 (n + 4)).toNat

end

end A183332.P14692152193256282005

/-! ## A183332.P1973395434651953291

`A183335(A141214(n+1))`
-/

namespace A183332.P1973395434651953291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (A141214 (n + 1)).toNat

end

end A183332.P1973395434651953291

/-!
# A183333: Number of n X 5 binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183333, there is no canonical definition to state claims against.
-/

/-! ## A183333.P14892820401870016609

`A183335(A000217(n+4)+5)`
-/

namespace A183333.P14892820401870016609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (A000217 (n + 4) + 5).toNat

end

end A183333.P14892820401870016609

/-! ## A183333.P554158822553758819

`A183335(A374005(n+1))`
-/

namespace A183333.P554158822553758819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (A374005 (n + 1)).toNat

end

end A183333.P554158822553758819

/-!
# A183334: Number of n X 6 binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183334, there is no canonical definition to state claims against.
-/

/-! ## A183334.P2879112337191838099

`A183335(A167499(n+4)+1)`
-/

namespace A183334.P2879112337191838099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (A167499 (n + 4) + 1).toNat

end

end A183334.P2879112337191838099

/-! ## A183334.P11700234356862386289

`A183335(A374007(n+1))`
-/

namespace A183334.P11700234356862386289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183335 (A374007 (n + 1)).toNat

end

end A183334.P11700234356862386289

/-!
# A183335: T(n,k) = Number of n X k binary arrays with each 1 adjacent to exactly two 0's.

The programs for A183335, there is no canonical definition to state claims against.
-/

/-! ## A183335.P10381532737007300079

`A196329(n+1)-A186034(A022167(n))`
-/

namespace A183335.P10381532737007300079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196329 (n + 1) - A186034 (A022167 n).toNat

end

end A183335.P10381532737007300079

/-! ## A183335.P13122183121108707413

`A196329(n+1)-A037800(A176791(n))`
-/

namespace A183335.P13122183121108707413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196329 (n + 1) - A037800 (A176791 n).toNat

end

end A183335.P13122183121108707413

/-! ## A183335.P3141179978798242986

`A196329(n+1)-A124763(A099594(n))`
-/

namespace A183335.P3141179978798242986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196329 (n + 1) - A124763 (A099594 n).toNat

end

end A183335.P3141179978798242986

/-! ## A183335.P2939322696647732329

`A196329(n+1)-A107846(A154336(n))`
-/

namespace A183335.P2939322696647732329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196329 (n + 1) - A107846 (A154336 n).toNat

end

end A183335.P2939322696647732329

/-! ## A183335.P16748616793544576678

`A196329(n+1)-A184159(A174545(n))`
-/

namespace A183335.P16748616793544576678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196329 (n + 1) - A184159 (A174545 n).toNat

end

end A183335.P16748616793544576678

/-!
# A183336: Number of n X 4 binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183336, the canonical program `A183336.P14946889241446976935` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183336 has offset 1).

The definition of A183336 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183336.P2687639901973193901

`ogf((1+3x+2x^2-x^3-x^4)/(1-x-x^2-2x^3+x^5))`
-/

namespace A183336.P2687639901973193901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 2, -1, -1] [1, -1, -1, -2, 0, 1] n

end

end A183336.P2687639901973193901

namespace A183336

/-- `ogf((1+3x+2x^2-x^3-x^4)/(1-x-x^2-2x^3+x^5))` -/
def P2687639901973193901.Spec : Prop :=
  ∀ n, P2687639901973193901.a n = A183336 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2687639901973193901.correct : P2687639901973193901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183336, Nat.add_sub_cancel, A183336.P2687639901973193901.a, A183336.P14946889241446976935.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183336

/-! ## A183336.P16643678868019359332

`a(n-1)+a(n-2)+2*a(n-3)-a(n-5)` with `a(0)=1, a(1)=4, a(2)=7, a(3)=12, a(4)=26`
-/

namespace A183336.P16643678868019359332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 7, 12, 26] fun n a =>
  a (n - 1) + a (n - 2) + 2 * a (n - 3) - a (n - 5)

end

end A183336.P16643678868019359332

namespace A183336

/-- `a(n-1)+a(n-2)+2*a(n-3)-a(n-5)` -/
def P16643678868019359332.Spec : Prop :=
  ∀ n, P16643678868019359332.a n = A183336 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16643678868019359332.correct : P16643678868019359332.Spec := by
  intro n
  simp only [A183336, Nat.add_sub_cancel, A183336.P16643678868019359332.a, A183336.P14946889241446976935.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183336

/-! ## A183336.P14946889241446976935

`a(n-1)+a(n-2)+2*a(n-3)-a(n-5)` with `a(0)=1, a(1)=4, a(2)=7, a(3)=12, a(4)=26`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183336

/-- `a(n-1)+a(n-2)+2*a(n-3)-a(n-5)` -/
def P14946889241446976935.Spec : Prop :=
  ∀ n, P14946889241446976935.a n = A183336 (n + 1)

theorem P14946889241446976935.correct : P14946889241446976935.Spec := by
  intro n
  simp only [A183336, Nat.add_sub_cancel]

end A183336

/-! ## A183336.P5478677776077892504

`A183342(A374004(n+1))`
-/

namespace A183336.P5478677776077892504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183342 (A374004 (n + 1)).toNat

end

end A183336.P5478677776077892504

namespace A183336

/-- `A183342(A374004(n+1))` -/
def P5478677776077892504.Spec : Prop :=
  ∀ n, P5478677776077892504.a n = A183336 (n + 1)

end A183336

/-!
# A183337: Number of n X 5 binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183337, the canonical program `A183337.P14341689747770219802` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183337 has offset 1).

The definition of A183337 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 260 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183337.P14341689747770219802

`ogf((1+5x+6x^2+2x^3+x^4-x^5-2x^6-x^7)/(1-x-x^2-5x^3-2x^4-x^5+x^7+x^8))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183337

/-- `ogf((1+5x+6x^2+2x^3+x^4-x^5-2x^6-x^7)/(1-x-x^2-5x^3-2x^4-x^5+x^7+x^8))` -/
def P14341689747770219802.Spec : Prop :=
  ∀ n, P14341689747770219802.a n = A183337 (n + 1)

theorem P14341689747770219802.correct : P14341689747770219802.Spec := by
  intro n
  simp only [A183337, Nat.add_sub_cancel]

end A183337

/-! ## A183337.P812761285410399589

`A183342(A374005(n+1))`
-/

namespace A183337.P812761285410399589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183342 (A374005 (n + 1)).toNat

end

end A183337.P812761285410399589

namespace A183337

/-- `A183342(A374005(n+1))` -/
def P812761285410399589.Spec : Prop :=
  ∀ n, P812761285410399589.a n = A183337 (n + 1)

end A183337

/-!
# A183338: Number of n X 6 binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183338, the canonical program `A183338.P6711767064101963007` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183338 has offset 1).

The definition of A183338 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183338.P6711767064101963007

`ogf((1+8x+12x^2+x^3-9x^4-22x^5-26x^6+5x^7+24x^8+6x^9-6x^10)/(1-x-2x^2-9x^3-6x^4+3x^5+10x^6+17x^7+7x^8-12x^9-12x^10+6x^11))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183338

/-- `ogf((1+8x+12x^2+x^3-9x^4-22x^5-26x^6+5x^7+24x^8+6x^9-6x^10)/(1-x-2x^2-9x^3-6x^4+3x^5+10x^6+17x^7+7x^8-12x^9-12x^10+6x^11))` -/
def P6711767064101963007.Spec : Prop :=
  ∀ n, P6711767064101963007.a n = A183338 (n + 1)

theorem P6711767064101963007.correct : P6711767064101963007.Spec := by
  intro n
  simp only [A183338, Nat.add_sub_cancel]

end A183338

/-! ## A183338.P4524016701097238558

`A183342(A374007(n+1))`
-/

namespace A183338.P4524016701097238558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183342 (A374007 (n + 1)).toNat

end

end A183338.P4524016701097238558

namespace A183338

/-- `A183342(A374007(n+1))` -/
def P4524016701097238558.Spec : Prop :=
  ∀ n, P4524016701097238558.a n = A183338 (n + 1)

end A183338

/-!
# A183339: Number of nX7 binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183339, there is no canonical definition to state claims against.
-/

/-! ## A183339.P7918911753067569727

`A183342(A374008(n+1))`
-/

namespace A183339.P7918911753067569727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183342 (A374008 (n + 1)).toNat

end

end A183339.P7918911753067569727

/-!
# A183340: Number of nX8 binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183340, there is no canonical definition to state claims against.
-/

/-! ## A183340.P11764516466359704006

`A183342(A374009(n+1))`
-/

namespace A183340.P11764516466359704006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183342 (A374009 (n + 1)).toNat

end

end A183340.P11764516466359704006

/-!
# A183341: Number of nX9 binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183341, there is no canonical definition to state claims against.
-/

/-! ## A183341.P2595261970638750084

`A183342(A374010(n+1))`
-/

namespace A183341.P2595261970638750084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183342 (A374010 (n + 1)).toNat

end

end A183341.P2595261970638750084

/-!
# A183342: T(n,k)=Number of nXk binary arrays with each 1 adjacent to exactly one 1 vertically and one 1 horizontally.

The programs for A183342, there is no canonical definition to state claims against.
-/

/-! ## A183342.P3048062230095334293

`A296313(n+1)+A092575(A056940(n))`
-/

namespace A183342.P3048062230095334293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) + A092575 (A056940 n).toNat

end

end A183342.P3048062230095334293

/-! ## A183342.P9414482020981049219

`A296313(n+1)+A286471(A319861(A219291(n+1)))`
-/

namespace A183342.P9414482020981049219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) + A286471 (A319861 (A219291 (n + 1)).toNat).toNat

end

end A183342.P9414482020981049219

/-! ## A183342.P2515012425617846191

`A183456(n+1)+A070204(A297720(n+1))`
-/

namespace A183342.P2515012425617846191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (n + 1) + A070204 (A297720 (n + 1)).toNat

end

end A183342.P2515012425617846191

/-! ## A183342.P16648234451046766475

`A351700(A146769(n))`
-/

namespace A183342.P16648234451046766475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351700 (A146769 n).toNat

end

end A183342.P16648234451046766475

/-!
# A183343: Number of n X n binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183343, there is no canonical definition to state claims against.
-/

/-! ## A183343.P11027025238273404181

`A183352(∑[4*n]+1)`
-/

namespace A183343.P11027025238273404181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183343.P11027025238273404181

/-! ## A183343.P9591175079453210001

`record[gcd(A080232(n), A183352(n+1))]`
-/

namespace A183343.P9591175079453210001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A080232 n) (A183352 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183343.P9591175079453210001

/-!
# A183344: Number of n X 2 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183344, the canonical program `A183344.P311142330518585721` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183344 has offset 1).

The definition of A183344 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 377 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183344.P15828116539403362887

`ogf((1+6x+x^2)/(1-x-x^2-x^3))`
-/

namespace A183344.P15828116539403362887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 1] [1, -1, -1, -1] n

end

end A183344.P15828116539403362887

namespace A183344

/-- `ogf((1+6x+x^2)/(1-x-x^2-x^3))` -/
def P15828116539403362887.Spec : Prop :=
  ∀ n, P15828116539403362887.a n = A183344 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15828116539403362887.correct : P15828116539403362887.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183344, Nat.add_sub_cancel, A183344.P15828116539403362887.a, A183344.P311142330518585721.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183344

/-! ## A183344.P16387809497799753494

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=7, a(2)=9`
-/

namespace A183344.P16387809497799753494
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 7, 9] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 3)

end

end A183344.P16387809497799753494

namespace A183344

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P16387809497799753494.Spec : Prop :=
  ∀ n, (P16387809497799753494.a n : ℤ) = A183344 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16387809497799753494.correct : P16387809497799753494.Spec := by
  intro n
  simp only [A183344, Nat.add_sub_cancel, A183344.P16387809497799753494.a, A183344.P311142330518585721.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183344

/-! ## A183344.P311142330518585721

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=7, a(2)=9`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183344

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P311142330518585721.Spec : Prop :=
  ∀ n, (P311142330518585721.a n : ℤ) = A183344 (n + 1)

theorem P311142330518585721.correct : P311142330518585721.Spec := by
  intro n
  simp only [A183344, Nat.add_sub_cancel]

end A183344

/-! ## A183344.P12663328478203303708

`A354784(n)+A214829(n)`
-/

namespace A183344.P12663328478203303708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354784 n + A214829 n

end

end A183344.P12663328478203303708

namespace A183344

/-- `A354784(n)+A214829(n)` -/
def P12663328478203303708.Spec : Prop :=
  ∀ n, P12663328478203303708.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12663328478203303708.correct : P12663328478203303708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P12663328478203303708.a, A183344.P311142330518585721.a] [A214829, A214829.P444946295997117671.a, A354784, A354784.P12902616897900981970.a]

end A183344

/-! ## A183344.P16569292651769928752

`A214829(n)+Δ[A000213(n)]`
-/

namespace A183344.P16569292651769928752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214829 n + (f1 (n + 1) - f1 n)

end

end A183344.P16569292651769928752

namespace A183344

/-- `A214829(n)+Δ[A000213(n)]` -/
def P16569292651769928752.Spec : Prop :=
  ∀ n, P16569292651769928752.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16569292651769928752.correct : P16569292651769928752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P16569292651769928752.f1, A183344.P16569292651769928752.a, A183344.P311142330518585721.a] [A000213, A000213.P15684087444544399495.a, A214829, A214829.P444946295997117671.a]

end A183344

/-! ## A183344.P5871211166791414476

`A276658(n+2)+A214826(n)`
-/

namespace A183344.P5871211166791414476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276658 (n + 2) + A214826 n

end

end A183344.P5871211166791414476

namespace A183344

/-- `A276658(n+2)+A214826(n)` -/
def P5871211166791414476.Spec : Prop :=
  ∀ n, P5871211166791414476.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5871211166791414476.correct : P5871211166791414476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P5871211166791414476.a, A183344.P311142330518585721.a] [A214826, A214826.P6158921752041550372.a, A276658, A276658.P15196334201113624955.a]

end A183344

/-! ## A183344.P13631029617836711006

`A214829(n)+2*A000073(n)`
-/

namespace A183344.P13631029617836711006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214829 n + 2 * A000073 n

end

end A183344.P13631029617836711006

namespace A183344

/-- `A214829(n)+2*A000073(n)` -/
def P13631029617836711006.Spec : Prop :=
  ∀ n, P13631029617836711006.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13631029617836711006.correct : P13631029617836711006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P13631029617836711006.a, A183344.P311142330518585721.a] [A000073, A000073.P7141908421961241923.a, A214829, A214829.P444946295997117671.a]

end A183344

/-! ## A183344.P1260431104836010314

`A354080(n)+A354080(n)-A000213(n)`
-/

namespace A183344.P1260431104836010314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354080 n + (A354080 n - A000213 n)

end

end A183344.P1260431104836010314

namespace A183344

/-- `A354080(n)+A354080(n)-A000213(n)` -/
def P1260431104836010314.Spec : Prop :=
  ∀ n, P1260431104836010314.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1260431104836010314.correct : P1260431104836010314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P1260431104836010314.a, A183344.P311142330518585721.a] [A000213, A000213.P15684087444544399495.a, A354080, A354080.P15343182891076839286.a]

end A183344

/-! ## A183344.P18391913936800376286

`A000213(n+1)+A214829(n)-A000213(n)`
-/

namespace A183344.P18391913936800376286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 1) + (A214829 n - A000213 n)

end

end A183344.P18391913936800376286

namespace A183344

/-- `A000213(n+1)+A214829(n)-A000213(n)` -/
def P18391913936800376286.Spec : Prop :=
  ∀ n, P18391913936800376286.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18391913936800376286.correct : P18391913936800376286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P18391913936800376286.a, A183344.P311142330518585721.a] [A000213, A000213.P15684087444544399495.a, A214829, A214829.P444946295997117671.a]

end A183344

/-! ## A183344.P3344851253404852777

`A075092(n+1)+A349700(n+1)-A001644(n)`
-/

namespace A183344.P3344851253404852777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075092 (n + 1) + (A349700 (n + 1) - A001644 n)

end

end A183344.P3344851253404852777

namespace A183344

/-- `A075092(n+1)+A349700(n+1)-A001644(n)` -/
def P3344851253404852777.Spec : Prop :=
  ∀ n, P3344851253404852777.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3344851253404852777.correct : P3344851253404852777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P3344851253404852777.a, A183344.P311142330518585721.a] [A001644, A001644.P17336155254844831474.a, A075092, A075092.P6266007929729109464.a, A349700, A349700.P11432835822873837181.a]

end A183344

/-! ## A183344.P10673254679303141613

`A000073(n)+6*A000073(n+1)+A000073(n+2)`
-/

namespace A183344.P10673254679303141613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + 6 * A000073 (n + 1) + A000073 (n + 2)

end

end A183344.P10673254679303141613

namespace A183344

/-- `A000073(n)+6*A000073(n+1)+A000073(n+2)` -/
def P10673254679303141613.Spec : Prop :=
  ∀ n, P10673254679303141613.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10673254679303141613.correct : P10673254679303141613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P10673254679303141613.a, A183344.P311142330518585721.a] [A000073, A000073.P7141908421961241923.a]

end A183344

/-! ## A183344.P16584828198899013452

`A214831(n)-2*A001590(n)`
-/

namespace A183344.P16584828198899013452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214831 n - 2 * A001590 n

end

end A183344.P16584828198899013452

namespace A183344

/-- `A214831(n)-2*A001590(n)` -/
def P16584828198899013452.Spec : Prop :=
  ∀ n, P16584828198899013452.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16584828198899013452.correct : P16584828198899013452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P16584828198899013452.a, A183344.P311142330518585721.a] [A001590, A001590.P10373931554695472874.a, A214831, A214831.P14865355771491433293.a]

end A183344

/-! ## A183344.P16466156577892252457

`2*A354080(n)-A000213(n)`
-/

namespace A183344.P16466156577892252457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A354080 n - A000213 n

end

end A183344.P16466156577892252457

namespace A183344

/-- `2*A354080(n)-A000213(n)` -/
def P16466156577892252457.Spec : Prop :=
  ∀ n, P16466156577892252457.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16466156577892252457.correct : P16466156577892252457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P16466156577892252457.a, A183344.P311142330518585721.a] [A000213, A000213.P15684087444544399495.a, A354080, A354080.P15343182891076839286.a]

end A183344

/-! ## A183344.P11068080094134090946

`A214831(n)-Δ[Δ[A000213(n)]]`
-/

namespace A183344.P11068080094134090946
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214831 n - (f1 (n + 1) - f1 n)

end

end A183344.P11068080094134090946

namespace A183344

/-- `A214831(n)-Δ[Δ[A000213(n)]]` -/
def P11068080094134090946.Spec : Prop :=
  ∀ n, P11068080094134090946.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11068080094134090946.correct : P11068080094134090946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P11068080094134090946.f2, A183344.P11068080094134090946.f1, A183344.P11068080094134090946.a, A183344.P311142330518585721.a] [A000213, A000213.P15684087444544399495.a, A214831, A214831.P14865355771491433293.a]

end A183344

/-! ## A183344.P2422831708936553493

`A214825(n)+Δ[A214825(n+1)]`
-/

namespace A183344.P2422831708936553493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214825 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214825 n + (f1 (n + 1) - f1 n)

end

end A183344.P2422831708936553493

namespace A183344

/-- `A214825(n)+Δ[A214825(n+1)]` -/
def P2422831708936553493.Spec : Prop :=
  ∀ n, P2422831708936553493.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2422831708936553493.correct : P2422831708936553493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P2422831708936553493.f1, A183344.P2422831708936553493.a, A183344.P311142330518585721.a] [A214825, A214825.P16612928525741229313.a]

end A183344

/-! ## A183344.P14041474632192887029

`A214831(n)-Δ[2*A000073(n)]`
-/

namespace A183344.P14041474632192887029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214831 n - (f1 (n + 1) - f1 n)

end

end A183344.P14041474632192887029

namespace A183344

/-- `A214831(n)-Δ[2*A000073(n)]` -/
def P14041474632192887029.Spec : Prop :=
  ∀ n, P14041474632192887029.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14041474632192887029.correct : P14041474632192887029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P14041474632192887029.f1, A183344.P14041474632192887029.a, A183344.P311142330518585721.a] [A000073, A000073.P7141908421961241923.a, A214831, A214831.P14865355771491433293.a]

end A183344

/-! ## A183344.P2748231767175440791

`∑[4*A000213(n)]-A001644(n)`
-/

namespace A183344.P2748231767175440791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000213 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001644 n

end

end A183344.P2748231767175440791

namespace A183344

/-- `∑[4*A000213(n)]-A001644(n)` -/
def P2748231767175440791.Spec : Prop :=
  ∀ n, P2748231767175440791.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2748231767175440791.correct : P2748231767175440791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P2748231767175440791.f1, A183344.P2748231767175440791.a, A183344.P311142330518585721.a] [A000213, A000213.P15684087444544399495.a, A001644, A001644.P17336155254844831474.a]

end A183344

/-! ## A183344.P13150214599381309249

`A081172(n+1)+A214831(n)-A214727(n)`
-/

namespace A183344.P13150214599381309249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081172 (n + 1) + (A214831 n - A214727 n)

end

end A183344.P13150214599381309249

namespace A183344

/-- `A081172(n+1)+A214831(n)-A214727(n)` -/
def P13150214599381309249.Spec : Prop :=
  ∀ n, P13150214599381309249.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13150214599381309249.correct : P13150214599381309249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P13150214599381309249.a, A183344.P311142330518585721.a] [A081172, A081172.P8597232712458185604.a, A214727, A214727.P11946142167153470616.a, A214831, A214831.P14865355771491433293.a]

end A183344

/-! ## A183344.P655280508530929926

`Δ[A280308(n+1)]`
-/

namespace A183344.P655280508530929926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183344.P655280508530929926

namespace A183344

/-- `Δ[A280308(n+1)]` -/
def P655280508530929926.Spec : Prop :=
  ∀ n, P655280508530929926.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P655280508530929926.correct : P655280508530929926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P655280508530929926.f1, A183344.P655280508530929926.a, A183344.P311142330518585721.a] [A280308, A280308.P6472469979355002779.a]

end A183344

/-! ## A183344.P4288163404094948134

`Δ[A274761(n)+A001644(n+1)]`
-/

namespace A183344.P4288163404094948134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274761 n + A001644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183344.P4288163404094948134

namespace A183344

/-- `Δ[A274761(n)+A001644(n+1)]` -/
def P4288163404094948134.Spec : Prop :=
  ∀ n, P4288163404094948134.a n = A183344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4288163404094948134.correct : P4288163404094948134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183344] [A183344.P4288163404094948134.f1, A183344.P4288163404094948134.a, A183344.P311142330518585721.a] [A001644, A001644.P17336155254844831474.a, A274761, A274761.P2246715194188723262.a]

end A183344

/-!
# A183345: Number of n X 3 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183345, the canonical program `A183345.P18416492273016040971` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183345 has offset 1).

The definition of A183345 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 300 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183345.P9495055530729950154

`ogf((1+8x+6x^2-3x^3-5x^4-x^5)/(1-x-x^2-3x^3-x^4+x^5+x^6))`
-/

namespace A183345.P9495055530729950154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 6, -3, -5, -1] [1, -1, -1, -3, -1, 1, 1] n

end

end A183345.P9495055530729950154

namespace A183345

/-- `ogf((1+8x+6x^2-3x^3-5x^4-x^5)/(1-x-x^2-3x^3-x^4+x^5+x^6))` -/
def P9495055530729950154.Spec : Prop :=
  ∀ n, P9495055530729950154.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P4257357406504659011

`a(n-1)+a(n-2)+3*a(n-3)+a(n-4)-a(n-5)-a(n-6)` with `a(0)=1, a(1)=9, a(2)=16, a(3)=25, a(4)=64, a(5)=144`
-/

namespace A183345.P4257357406504659011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 16, 25, 64, 144] fun n a =>
  a (n - 1) + a (n - 2) + 3 * a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6)

end

end A183345.P4257357406504659011

namespace A183345

/-- `a(n-1)+a(n-2)+3*a(n-3)+a(n-4)-a(n-5)-a(n-6)` -/
def P4257357406504659011.Spec : Prop :=
  ∀ n, P4257357406504659011.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P18416492273016040971

`∑[a(n-1)+a(n-3)]²` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183345

/-- `∑[a(n-1)+a(n-3)]²` -/
def P18416492273016040971.Spec : Prop :=
  ∀ n, (P18416492273016040971.a n : ℤ) = A183345 (n + 1)

theorem P18416492273016040971.correct : P18416492273016040971.Spec := by
  intro n
  simp only [A183345, Nat.add_sub_cancel]

end A183345

/-! ## A183345.P2539238894643982427

`(1-A288429(n))²`
-/

namespace A183345.P2539238894643982427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A288429 n) ^ 2

end

end A183345.P2539238894643982427

namespace A183345

/-- `(1-A288429(n))²` -/
def P2539238894643982427.Spec : Prop :=
  ∀ n, P2539238894643982427.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P7613885985201154853

`A179070(n+3)²`
-/

namespace A183345.P7613885985201154853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179070 (n + 3) ^ 2

end

end A183345.P7613885985201154853

namespace A183345

/-- `A179070(n+3)²` -/
def P7613885985201154853.Spec : Prop :=
  ∀ n, P7613885985201154853.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P14005802085084095249

`Δ[A170933(n+1)]²`
-/

namespace A183345.P14005802085084095249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170933 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183345.P14005802085084095249

namespace A183345

/-- `Δ[A170933(n+1)]²` -/
def P14005802085084095249.Spec : Prop :=
  ∀ n, P14005802085084095249.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P11427291034550166462

`Δ[A288429(n+2)]²`
-/

namespace A183345.P11427291034550166462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288429 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183345.P11427291034550166462

namespace A183345

/-- `Δ[A288429(n+2)]²` -/
def P11427291034550166462.Spec : Prop :=
  ∀ n, P11427291034550166462.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P9125948178877403934

`Δ[A196382(n+4)]²`
-/

namespace A183345.P9125948178877403934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196382 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183345.P9125948178877403934

namespace A183345

/-- `Δ[A196382(n+4)]²` -/
def P9125948178877403934.Spec : Prop :=
  ∀ n, P9125948178877403934.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P15359776743401666086

`(A196382(n+2)+1)²`
-/

namespace A183345.P15359776743401666086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A196382 (n + 2) + 1) ^ 2

end

end A183345.P15359776743401666086

namespace A183345

/-- `(A196382(n+2)+1)²` -/
def P15359776743401666086.Spec : Prop :=
  ∀ n, P15359776743401666086.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P9492666076654110245

`(Δ[A069241(n+1)]+1)²`
-/

namespace A183345.P9492666076654110245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) ^ 2

end

end A183345.P9492666076654110245

namespace A183345

/-- `(Δ[A069241(n+1)]+1)²` -/
def P9492666076654110245.Spec : Prop :=
  ∀ n, P9492666076654110245.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P4261785190085664326

`record[A179070(A052938(n))²]`
-/

namespace A183345.P4261785190085664326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179070 (A052938 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183345.P4261785190085664326

namespace A183345

/-- `record[A179070(A052938(n))²]` -/
def P4261785190085664326.Spec : Prop :=
  ∀ n, P4261785190085664326.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P17791688759362781845

`(A077868(n)+1-A078012(n))²`
-/

namespace A183345.P17791688759362781845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077868 n + (1 - A078012 n)) ^ 2

end

end A183345.P17791688759362781845

namespace A183345

/-- `(A077868(n)+1-A078012(n))²` -/
def P17791688759362781845.Spec : Prop :=
  ∀ n, P17791688759362781845.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P13301601806279888915

`(A164316(n+1)-A000930(n))²`
-/

namespace A183345.P13301601806279888915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A164316 (n + 1) - A000930 n) ^ 2

end

end A183345.P13301601806279888915

namespace A183345

/-- `(A164316(n+1)-A000930(n))²` -/
def P13301601806279888915.Spec : Prop :=
  ∀ n, P13301601806279888915.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P16299408529618183325

`(A170934(n+2)-A170934(n))²`
-/

namespace A183345.P16299408529618183325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A170934 (n + 2) - A170934 n) ^ 2

end

end A183345.P16299408529618183325

namespace A183345

/-- `(A170934(n+2)-A170934(n))²` -/
def P16299408529618183325.Spec : Prop :=
  ∀ n, P16299408529618183325.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P15422381984126359707

`(2*A097333(n)-A058278(n))²`
-/

namespace A183345.P15422381984126359707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A097333 n - A058278 n) ^ 2

end

end A183345.P15422381984126359707

namespace A183345

/-- `(2*A097333(n)-A058278(n))²` -/
def P15422381984126359707.Spec : Prop :=
  ∀ n, P15422381984126359707.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P245419574263380608

`Δ[A068921(n)+∑[A068921(n)]]²`
-/

namespace A183345.P245419574263380608
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183345.P245419574263380608

namespace A183345

/-- `Δ[A068921(n)+∑[A068921(n)]]²` -/
def P245419574263380608.Spec : Prop :=
  ∀ n, P245419574263380608.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P3534059489409318515

`(A003410(n+1)-A058278(n+1))²`
-/

namespace A183345.P3534059489409318515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003410 (n + 1) - A058278 (n + 1)) ^ 2

end

end A183345.P3534059489409318515

namespace A183345

/-- `(A003410(n+1)-A058278(n+1))²` -/
def P3534059489409318515.Spec : Prop :=
  ∀ n, P3534059489409318515.a n = A183345 (n + 1)

end A183345

/-! ## A183345.P11892777639575384930

`(A196204(n+1)-(A001595(n)+1))²`
-/

namespace A183345.P11892777639575384930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A196204 (n + 1) - (A001595 n + 1)) ^ 2

end

end A183345.P11892777639575384930

namespace A183345

/-- `(A196204(n+1)-(A001595(n)+1))²` -/
def P11892777639575384930.Spec : Prop :=
  ∀ n, P11892777639575384930.a n = A183345 (n + 1)

end A183345

/-!
# A183346: Number of n X 4 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183346, the canonical program `A183346.P2967075168564394136` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183346 has offset 1).

The definition of A183346 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 258 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183346.P2967075168564394136

`ogf((1+16x+7x^2+17x^3+3x^4-10x^5-9x^6-x^7)/(1-x-x^2-4x^3-4x^4-3x^5+x^6+2x^7+x^8))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183346

/-- `ogf((1+16x+7x^2+17x^3+3x^4-10x^5-9x^6-x^7)/(1-x-x^2-4x^3-4x^4-3x^5+x^6+2x^7+x^8))` -/
def P2967075168564394136.Spec : Prop :=
  ∀ n, P2967075168564394136.a n = A183346 (n + 1)

theorem P2967075168564394136.correct : P2967075168564394136.Spec := by
  intro n
  simp only [A183346, Nat.add_sub_cancel]

end A183346

/-! ## A183346.P531443853811716293

`A183352(A055999(n)+10)`
-/

namespace A183346.P531443853811716293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A055999 n + 10).toNat

end

end A183346.P531443853811716293

namespace A183346

/-- `A183352(A055999(n)+10)` -/
def P531443853811716293.Spec : Prop :=
  ∀ n, P531443853811716293.a n = A183346 (n + 1)

end A183346

/-! ## A183346.P2238235434228118021

`A183352(A374004(n+1))`
-/

namespace A183346.P2238235434228118021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A374004 (n + 1)).toNat

end

end A183346.P2238235434228118021

namespace A183346

/-- `A183352(A374004(n+1))` -/
def P2238235434228118021.Spec : Prop :=
  ∀ n, P2238235434228118021.a n = A183346 (n + 1)

end A183346

/-!
# A183347: Number of nX5 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183347, there is no canonical definition to state claims against.
-/

/-! ## A183347.P13710800807558199636

`A183352(A167499(n+3))`
-/

namespace A183347.P13710800807558199636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A167499 (n + 3)).toNat

end

end A183347.P13710800807558199636

/-! ## A183347.P14630532134819061307

`A183352(A374005(n+1))`
-/

namespace A183347.P14630532134819061307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A374005 (n + 1)).toNat

end

end A183347.P14630532134819061307

/-!
# A183348: Number of nX6 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183348, there is no canonical definition to state claims against.
-/

/-! ## A183348.P14955385584629606705

`A183352(A000217(n+5)+6)`
-/

namespace A183348.P14955385584629606705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A000217 (n + 5) + 6).toNat

end

end A183348.P14955385584629606705

/-! ## A183348.P1541050217150726089

`A183352(A374007(n+1))`
-/

namespace A183348.P1541050217150726089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A374007 (n + 1)).toNat

end

end A183348.P1541050217150726089

/-!
# A183349: Number of nX7 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183349, there is no canonical definition to state claims against.
-/

/-! ## A183349.P13857351911272585711

`A183352(A167614(n+5)+4)`
-/

namespace A183349.P13857351911272585711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A167614 (n + 5) + 4).toNat

end

end A183349.P13857351911272585711

/-! ## A183349.P7808416442638534837

`A183352(A374008(n+1))`
-/

namespace A183349.P7808416442638534837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A374008 (n + 1)).toNat

end

end A183349.P7808416442638534837

/-!
# A183350: Number of nX8 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183350, there is no canonical definition to state claims against.
-/

/-! ## A183350.P13812730721112021171

`A183352(A000217(n+7)+8)`
-/

namespace A183350.P13812730721112021171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A000217 (n + 7) + 8).toNat

end

end A183350.P13812730721112021171

/-! ## A183350.P10702634771346984403

`A183352(A374009(n+1))`
-/

namespace A183350.P10702634771346984403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A374009 (n + 1)).toNat

end

end A183350.P10702634771346984403

/-!
# A183351: Number of nX9 binary arrays with each 1 adjacent to exactly one 0 vertically and one 0 horizontally.

The programs for A183351, there is no canonical definition to state claims against.
-/

/-! ## A183351.P1656742718255199310

`A183352(A000217(n+8)+9)`
-/

namespace A183351.P1656742718255199310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A000217 (n + 8) + 9).toNat

end

end A183351.P1656742718255199310

/-! ## A183351.P7423990996630126537

`A183352(A374010(n+1))`
-/

namespace A183351.P7423990996630126537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183352 (A374010 (n + 1)).toNat

end

end A183351.P7423990996630126537

/-!
# A183353: One quarter the number of n X n 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183353, the canonical program `A183353.P8172612219232151983` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183353 has offset 1).

The definition of A183353 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183353.P8172612219232151983

`A002001(n)*A184534(3*n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183353

/-- `A002001(n)*A184534(3*n+1)` -/
def P8172612219232151983.Spec : Prop :=
  ∀ n, P8172612219232151983.a n = A183353 (n + 1)

theorem P8172612219232151983.correct : P8172612219232151983.Spec := by
  intro n
  simp only [A183353, Nat.add_sub_cancel]

end A183353

/-! ## A183353.P10439205789763157323

`A183362(∑[4*n]+1)`
-/

namespace A183353.P10439205789763157323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183353.P10439205789763157323

namespace A183353

/-- `A183362(∑[4*n]+1)` -/
def P10439205789763157323.Spec : Prop :=
  ∀ n, P10439205789763157323.a n = A183353 (n + 1)

end A183353

/-! ## A183353.P18083946234390450027

`record[A183362(Δ[A235355(n)])]`
-/

namespace A183353.P18083946234390450027
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183353.P18083946234390450027

namespace A183353

/-- `record[A183362(Δ[A235355(n)])]` -/
def P18083946234390450027.Spec : Prop :=
  ∀ n, P18083946234390450027.a n = A183353 (n + 1)

end A183353

/-! ## A183353.P17008694026648415608

`record[A003982(n)*A183362(n+1)]`
-/

namespace A183353.P17008694026648415608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183362 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183353.P17008694026648415608

namespace A183353

/-- `record[A003982(n)*A183362(n+1)]` -/
def P17008694026648415608.Spec : Prop :=
  ∀ n, P17008694026648415608.a n = A183353 (n + 1)

end A183353

/-! ## A183353.P511311047594179363

`record[A183362(n+1)*A214505(n)]`
-/

namespace A183353.P511311047594179363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (n + 1) * A214505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183353.P511311047594179363

namespace A183353

/-- `record[A183362(n+1)*A214505(n)]` -/
def P511311047594179363.Spec : Prop :=
  ∀ n, P511311047594179363.a n = A183353 (n + 1)

end A183353

/-!
# A183354: One quarter the number of nX2 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183354, the canonical program `A183354.P6000581340715906536` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183354 has offset 1).

The definition of A183354 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183354.P6000581340715906536

`4*a(n-1)` with `a(0)=4, a(1)=36`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183354

/-- `4*a(n-1)` -/
def P6000581340715906536.Spec : Prop :=
  ∀ n, (P6000581340715906536.a n : ℤ) = A183354 (n + 1)

theorem P6000581340715906536.correct : P6000581340715906536.Spec := by
  intro n
  simp only [A183354, Nat.add_sub_cancel]

end A183354

/-! ## A183354.P9098523091063412229

`ogf((4+20x)/(1-4x))`
-/

namespace A183354.P9098523091063412229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 20] [1, -4] n

end

end A183354.P9098523091063412229

namespace A183354

/-- `ogf((4+20x)/(1-4x))` -/
def P9098523091063412229.Spec : Prop :=
  ∀ n, P9098523091063412229.a n = A183354 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9098523091063412229.correct : P9098523091063412229.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183354, Nat.add_sub_cancel, A183354.P9098523091063412229.a, A183354.P6000581340715906536.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183354

/-! ## A183354.P3977365829791321261

`record[2*T(n-1,k)]²` with `a(0)=2, a(1)=6`
-/

namespace A183354.P3977365829791321261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 6] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A183354.P3977365829791321261

namespace A183354

/-- `record[2*T(n-1,k)]²` -/
def P3977365829791321261.Spec : Prop :=
  ∀ n, (P3977365829791321261.a n : ℤ) = A183354 (n + 1)

end A183354

/-! ## A183354.P4788111895434937200

`Δ[or(1, (-2)^n)]²`
-/

namespace A183354.P4788111895434937200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-2) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183354.P4788111895434937200

namespace A183354

/-- `Δ[or(1, (-2)^n)]²` -/
def P4788111895434937200.Spec : Prop :=
  ∀ n, P4788111895434937200.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P15329241772948996416

`and(3*2^n, -2)²`
-/

namespace A183354.P15329241772948996416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * 2 ^ n : ℤ) (-2) ^ 2

end

end A183354.P15329241772948996416

namespace A183354

/-- `and(3*2^n, -2)²` -/
def P15329241772948996416.Spec : Prop :=
  ∀ n, P15329241772948996416.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P8768189575391229847

`Δ[or(1, (-2)^n)]^2`
-/

namespace A183354.P8768189575391229847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-2) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183354.P8768189575391229847

namespace A183354

/-- `Δ[or(1, (-2)^n)]^2` -/
def P8768189575391229847.Spec : Prop :=
  ∀ n, P8768189575391229847.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P17247604803526811447

`Δ[and((-2)^n, -2)]²`
-/

namespace A183354.P17247604803526811447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-2) ^ n) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183354.P17247604803526811447

namespace A183354

/-- `Δ[and((-2)^n, -2)]²` -/
def P17247604803526811447.Spec : Prop :=
  ∀ n, P17247604803526811447.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P9480436127019158345

`record[4*T(n-1,k)]` with `a(0)=4, a(1)=-57, a(2)=-15, a(3)=36`
-/

namespace A183354.P9480436127019158345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, -57, -15, 36] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183354.P9480436127019158345

namespace A183354

/-- `record[4*T(n-1,k)]` -/
def P9480436127019158345.Spec : Prop :=
  ∀ n, P9480436127019158345.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P12667833233434682142

`(1-or(1, 3*2^n))²`
-/

namespace A183354.P12667833233434682142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.lor 1 (3 * 2 ^ n) : ℤ)) ^ 2

end

end A183354.P12667833233434682142

namespace A183354

/-- `(1-or(1, 3*2^n))²` -/
def P12667833233434682142.Spec : Prop :=
  ∀ n, P12667833233434682142.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P1497451704006663669

`∏[-a(n-1)]²` with `a(0)=2, a(1)=3, a(2)=2`
-/

namespace A183354.P1497451704006663669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 2] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A183354.P1497451704006663669

namespace A183354

/-- `∏[-a(n-1)]²` -/
def P1497451704006663669.Spec : Prop :=
  ∀ n, P1497451704006663669.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P16856978112006569158

`abs(∏[-a(n-1)])` with `a(0)=4, a(1)=9, a(2)=4`
-/

namespace A183354.P16856978112006569158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 9, 4] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A183354.P16856978112006569158

namespace A183354

/-- `abs(∏[-a(n-1)])` -/
def P16856978112006569158.Spec : Prop :=
  ∀ n, P16856978112006569158.a n = A183354 (n + 1)

end A183354

/-! ## A183354.P18329539614422269377

`a(n-1)/(1/2)²` with `a(0)=4, a(1)=36`
-/

namespace A183354.P18329539614422269377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 36] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2

end

end A183354.P18329539614422269377

namespace A183354

/-- `a(n-1)/(1/2)²` -/
def P18329539614422269377.Spec : Prop :=
  ∀ n, P18329539614422269377.a n = (A183354 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18329539614422269377.correct : P18329539614422269377.Spec := by
  sequence_tactic Tactics.offset_window_closers [A183354] [A183354.P18329539614422269377.a, A183354.P6000581340715906536.a] []

end A183354

/-! ## A183354.P2710637608476431162

`∑[a(n-1)+a(n-1)]²` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A183354.P2710637608476431162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 6] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A183354.P2710637608476431162

namespace A183354

/-- `∑[a(n-1)+a(n-1)]²` -/
def P2710637608476431162.Spec : Prop :=
  ∀ n, (P2710637608476431162.a n : ℤ) = A183354 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2710637608476431162.correct : P2710637608476431162.Spec := by
  sequence_tactic Tactics.offset_window_closers [A183354] [A183354.P2710637608476431162.f1, A183354.P2710637608476431162.a, A183354.P6000581340715906536.a] []

end A183354

/-! ## A183354.P5520110910163948091

`Δ[A271017(n)]`
-/

namespace A183354.P5520110910163948091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183354.P5520110910163948091

namespace A183354

/-- `Δ[A271017(n)]` -/
def P5520110910163948091.Spec : Prop :=
  ∀ n, P5520110910163948091.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5520110910163948091.correct : P5520110910163948091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P5520110910163948091.f1, A183354.P5520110910163948091.a, A183354.P6000581340715906536.a] [A271017, A271017.P15781188258588258564.a]

end A183354

/-! ## A183354.P10861546407707027280

`∑[A058764(n)]²`
-/

namespace A183354.P10861546407707027280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A183354.P10861546407707027280

namespace A183354

/-- `∑[A058764(n)]²` -/
def P10861546407707027280.Spec : Prop :=
  ∀ n, P10861546407707027280.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10861546407707027280.correct : P10861546407707027280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P10861546407707027280.f1, A183354.P10861546407707027280.a, A183354.P6000581340715906536.a] [A058764, A058764.P7242570610008364563.a]

end A183354

/-! ## A183354.P6721923830760435673

`Δ[A068156(n)]²`
-/

namespace A183354.P6721923830760435673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068156 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A183354.P6721923830760435673

namespace A183354

/-- `Δ[A068156(n)]²` -/
def P6721923830760435673.Spec : Prop :=
  ∀ n, P6721923830760435673.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6721923830760435673.correct : P6721923830760435673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P6721923830760435673.f1, A183354.P6721923830760435673.a, A183354.P6000581340715906536.a] [A068156, A068156.P1770333181684600762.a]

end A183354

/-! ## A183354.P5356762010238323078

`(A052940(n)+1)²`
-/

namespace A183354.P5356762010238323078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052940 n + 1) ^ 2

end

end A183354.P5356762010238323078

namespace A183354

/-- `(A052940(n)+1)²` -/
def P5356762010238323078.Spec : Prop :=
  ∀ n, P5356762010238323078.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5356762010238323078.correct : P5356762010238323078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P5356762010238323078.a, A183354.P6000581340715906536.a] [A052940, A052940.P7058618808239715527.a]

end A183354

/-! ## A183354.P18251784345293721828

`A111286(n+2)²`
-/

namespace A183354.P18251784345293721828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111286 (n + 2) ^ 2

end

end A183354.P18251784345293721828

namespace A183354

/-- `A111286(n+2)²` -/
def P18251784345293721828.Spec : Prop :=
  ∀ n, P18251784345293721828.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18251784345293721828.correct : P18251784345293721828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P18251784345293721828.a, A183354.P6000581340715906536.a] [A111286, A111286.P3549598627187142190.a]

end A183354

/-! ## A183354.P6947764432937457950

`(2*A003945(n))²`
-/

namespace A183354.P6947764432937457950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A003945 n) ^ 2

end

end A183354.P6947764432937457950

namespace A183354

/-- `(2*A003945(n))²` -/
def P6947764432937457950.Spec : Prop :=
  ∀ n, P6947764432937457950.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6947764432937457950.correct : P6947764432937457950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P6947764432937457950.a, A183354.P6000581340715906536.a] [A003945, A003945.P12788170286662564492.a]

end A183354

/-! ## A183354.P8376405233728768919

`4*A084431(2*n)`
-/

namespace A183354.P8376405233728768919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A084431 (2 * n)

end

end A183354.P8376405233728768919

namespace A183354

/-- `4*A084431(2*n)` -/
def P8376405233728768919.Spec : Prop :=
  ∀ n, P8376405233728768919.a n = A183354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8376405233728768919.correct : P8376405233728768919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183354] [A183354.P8376405233728768919.a, A183354.P6000581340715906536.a] [A084431, A084431.P6506379133463896881.a]

end A183354

/-!
# A183355: One quarter the number of nX3 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183355, the canonical program `A183355.P12177295947007754359` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183355 has offset 1).

The definition of A183355 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 207 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183355.P12177295947007754359

`3*a(n-1)` with `a(0)=12, a(1)=144`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183355

/-- `3*a(n-1)` -/
def P12177295947007754359.Spec : Prop :=
  ∀ n, (P12177295947007754359.a n : ℤ) = A183355 (n + 1)

theorem P12177295947007754359.correct : P12177295947007754359.Spec := by
  intro n
  simp only [A183355, Nat.add_sub_cancel]

end A183355

/-! ## A183355.P7351200974842294565

`abs(∏[-a(n-1)])` with `a(0)=12, a(1)=12, a(2)=3`
-/

namespace A183355.P7351200974842294565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [12, 12, 3] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A183355.P7351200974842294565

namespace A183355

/-- `abs(∏[-a(n-1)])` -/
def P7351200974842294565.Spec : Prop :=
  ∀ n, P7351200974842294565.a n = A183355 (n + 1)

end A183355

/-! ## A183355.P605885297421813603

`record[∏[3/a(n-1)]]` with `a(0)=12, a(1)=12`
-/

namespace A183355.P605885297421813603
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [12, 12] fun n f2 =>
  3 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183355.P605885297421813603

namespace A183355

/-- `record[∏[3/a(n-1)]]` -/
def P605885297421813603.Spec : Prop :=
  ∀ n, P605885297421813603.a n = (A183355 (n + 1) : ℚ)

end A183355

/-! ## A183355.P7574890777674386548

`gcd(4, 2^(n+1))²*3^(n+1)`
-/

namespace A183355.P7574890777674386548
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 (2 ^ (n + 1)) ^ 2 * 3 ^ (n + 1)

end

end A183355.P7574890777674386548

namespace A183355

/-- `gcd(4, 2^(n+1))²*3^(n+1)` -/
def P7574890777674386548.Spec : Prop :=
  ∀ n, (P7574890777674386548.a n : ℤ) = A183355 (n + 1)

end A183355

/-! ## A183355.P2849588762278245559

`3^(n+1)*A170836(n+2)`
-/

namespace A183355.P2849588762278245559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) * A170836 (n + 2)

end

end A183355.P2849588762278245559

namespace A183355

/-- `3^(n+1)*A170836(n+2)` -/
def P2849588762278245559.Spec : Prop :=
  ∀ n, P2849588762278245559.a n = A183355 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2849588762278245559.correct : P2849588762278245559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183355] [A183355.P2849588762278245559.a, A183355.P12177295947007754359.a] [A170836, A170836.P14270454318042908875.a]

end A183355

/-! ## A183355.P8184030183106746391

`A040132(n)*A099856(n)`
-/

namespace A183355.P8184030183106746391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040132 n * A099856 n

end

end A183355.P8184030183106746391

namespace A183355

/-- `A040132(n)*A099856(n)` -/
def P8184030183106746391.Spec : Prop :=
  ∀ n, P8184030183106746391.a n = A183355 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8184030183106746391.correct : P8184030183106746391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183355] [A183355.P8184030183106746391.a, A183355.P12177295947007754359.a] [A040132, A040132.P8934197862069088180.a, A099856, A099856.P16025205025310371230.a]

end A183355

/-! ## A183355.P3757373177274826273

`A040000(n)²*A003946(n+2)`
-/

namespace A183355.P3757373177274826273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n ^ 2 * A003946 (n + 2)

end

end A183355.P3757373177274826273

namespace A183355

/-- `A040000(n)²*A003946(n+2)` -/
def P3757373177274826273.Spec : Prop :=
  ∀ n, P3757373177274826273.a n = A183355 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3757373177274826273.correct : P3757373177274826273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183355] [A183355.P3757373177274826273.a, A183355.P12177295947007754359.a] [A003946, A003946.P16906267465822723131.a, A040000, A040000.P13981935369101830614.a]

end A183355

/-! ## A183355.P8921525702532285631

`A062723(2*(n+1))*A062723(n+3)`
-/

namespace A183355.P8921525702532285631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062723 (2 * (n + 1)) * A062723 (n + 3)

end

end A183355.P8921525702532285631

namespace A183355

/-- `A062723(2*(n+1))*A062723(n+3)` -/
def P8921525702532285631.Spec : Prop :=
  ∀ n, P8921525702532285631.a n = A183355 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8921525702532285631.correct : P8921525702532285631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183355] [A183355.P8921525702532285631.a, A183355.P12177295947007754359.a] [A062723, A062723.P9486667925191016550.a]

end A183355

/-!
# A183356: One quarter the number of n X 4 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183356, the canonical program `A183356.P13320275883136781663` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183356 has offset 1).

The definition of A183356 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 234 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183356.P14408186213287984583

`ogf((36+504x+72x^2-108x^3)/(1-2x-2x^2+x^3))`
-/

namespace A183356.P14408186213287984583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [36, 504, 72, -108] [1, -2, -2, 1] n

end

end A183356.P14408186213287984583

namespace A183356

/-- `ogf((36+504x+72x^2-108x^3)/(1-2x-2x^2+x^3))` -/
def P14408186213287984583.Spec : Prop :=
  ∀ n, P14408186213287984583.a n = A183356 (n + 1)

end A183356

/-! ## A183356.P13320275883136781663

`(A022346(n+2)/ceil(2/(n+1)))²`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A183356

/-- `(A022346(n+2)/ceil(2/(n+1)))²` -/
def P13320275883136781663.Spec : Prop :=
  ∀ n, P13320275883136781663.a n = (A183356 (n + 1) : ℚ)

end A183356

/-! ## A183356.P17762426096919626685

`(Δ[A154691(n)]*A040006(n))²`
-/

namespace A183356.P17762426096919626685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) * A040006 n) ^ 2

end

end A183356.P17762426096919626685

namespace A183356

/-- `(Δ[A154691(n)]*A040006(n))²` -/
def P17762426096919626685.Spec : Prop :=
  ∀ n, P17762426096919626685.a n = A183356 (n + 1)

end A183356

/-! ## A183356.P12568392107924084863

`(record[A212804(n)]*A040030(n))²`
-/

namespace A183356.P12568392107924084863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A040030 n) ^ 2

end

end A183356.P12568392107924084863

namespace A183356

/-- `(record[A212804(n)]*A040030(n))²` -/
def P12568392107924084863.Spec : Prop :=
  ∀ n, P12568392107924084863.a n = A183356 (n + 1)

end A183356

/-! ## A183356.P1378477659682458518

`A000045(n+2)²*A040030(n)²`
-/

namespace A183356.P1378477659682458518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) ^ 2 * A040030 n ^ 2

end

end A183356.P1378477659682458518

namespace A183356

/-- `A000045(n+2)²*A040030(n)²` -/
def P1378477659682458518.Spec : Prop :=
  ∀ n, P1378477659682458518.a n = A183356 (n + 1)

end A183356

/-! ## A183356.P3046488716970092613

`(3*A000045(n+2)*A040002(n))²`
-/

namespace A183356.P3046488716970092613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A000045 (n + 2) * A040002 n) ^ 2

end

end A183356.P3046488716970092613

namespace A183356

/-- `(3*A000045(n+2)*A040002(n))²` -/
def P3046488716970092613.Spec : Prop :=
  ∀ n, P3046488716970092613.a n = A183356 (n + 1)

end A183356

/-! ## A183356.P12702298882218934505

`(6*A204922(∑[n+2]-1))²`
-/

namespace A183356.P12702298882218934505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * A204922 (∑ j ∈ Finset.range (n + 1), f1 j - 1)) ^ 2

end

end A183356.P12702298882218934505

namespace A183356

/-- `(6*A204922(∑[n+2]-1))²` -/
def P12702298882218934505.Spec : Prop :=
  ∀ n, P12702298882218934505.a n = A183356 (n + 1)

end A183356

/-! ## A183356.P8524741822091416740

`(6*A220062(A052905(n+2)))²`
-/

namespace A183356.P8524741822091416740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * A220062 (A052905 (n + 2)).toNat) ^ 2

end

end A183356.P8524741822091416740

namespace A183356

/-- `(6*A220062(A052905(n+2)))²` -/
def P8524741822091416740.Spec : Prop :=
  ∀ n, P8524741822091416740.a n = A183356 (n + 1)

end A183356

/-!
# A183357: One quarter the number of n X 5 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183357, the canonical program `A183357.P17685910090862648882` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183357 has offset 1).

The definition of A183357 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 254 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183357.P17685910090862648882

`6*(A222835(1+n)-A000007(n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183357

/-- `6*(A222835(1+n)-A000007(n))` -/
def P17685910090862648882.Spec : Prop :=
  ∀ n, P17685910090862648882.a n = A183357 (n + 1)

theorem P17685910090862648882.correct : P17685910090862648882.Spec := by
  intro n
  simp only [A183357, Nat.add_sub_cancel]

end A183357

/-! ## A183357.P7257025305210055865

`6*(A222835(n+1)-A135528(A001748(n+1)))`
-/

namespace A183357.P7257025305210055865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A222835 (n + 1) - A135528 (A001748 (n + 1)).toNat)

end

end A183357.P7257025305210055865

namespace A183357

/-- `6*(A222835(n+1)-A135528(A001748(n+1)))` -/
def P7257025305210055865.Spec : Prop :=
  ∀ n, P7257025305210055865.a n = A183357 (n + 1)

end A183357

/-! ## A183357.P3965738063304525538

`A183362(∑[n+4]+11)`
-/

namespace A183357.P3965738063304525538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A183357.P3965738063304525538

namespace A183357

/-- `A183362(∑[n+4]+11)` -/
def P3965738063304525538.Spec : Prop :=
  ∀ n, P3965738063304525538.a n = A183357 (n + 1)

end A183357

/-!
# A183358: One quarter the number of nX6 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183358, there is no canonical definition to state claims against.
-/

/-! ## A183358.P5134268460655778219

`6*(A222836(n+1)-A000007(n))`
-/

namespace A183358.P5134268460655778219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A222836 (n + 1) - A000007 n)

end

end A183358.P5134268460655778219

/-! ## A183358.P1069150918335248157

`A183362(∑[n+5]+16)`
-/

namespace A183358.P1069150918335248157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A183358.P1069150918335248157

/-!
# A183359: One quarter the number of nX7 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183359, there is no canonical definition to state claims against.
-/

/-! ## A183359.P5066100183806733166

`6*(A222837(n+1)-A000007(n))`
-/

namespace A183359.P5066100183806733166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A222837 (n + 1) - A000007 n)

end

end A183359.P5066100183806733166

/-! ## A183359.P16235274103890722392

`A183362(A056119(n)+28)`
-/

namespace A183359.P16235274103890722392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (A056119 n + 28).toNat

end

end A183359.P16235274103890722392

/-! ## A183359.P1666017489278747529

`A183362(A374008(n+1))`
-/

namespace A183359.P1666017489278747529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (A374008 (n + 1)).toNat

end

end A183359.P1666017489278747529

/-!
# A183360: One quarter the number of n X 8 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183360, there is no canonical definition to state claims against.
-/

/-! ## A183360.P10162697317596535188

`A183362(A167487(n+6)+1)`
-/

namespace A183360.P10162697317596535188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (A167487 (n + 6) + 1).toNat

end

end A183360.P10162697317596535188

/-! ## A183360.P962224101886926177

`A183362(A374009(n+1))`
-/

namespace A183360.P962224101886926177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (A374009 (n + 1)).toNat

end

end A183360.P962224101886926177

/-!
# A183361: One quarter the number of nX9 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183361, there is no canonical definition to state claims against.
-/

/-! ## A183361.P12681233109428354316

`A183362(A000217(n+8)+9)`
-/

namespace A183361.P12681233109428354316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (A000217 (n + 8) + 9).toNat

end

end A183361.P12681233109428354316

/-! ## A183361.P10835076789998413909

`A183362(A374010(n+1))`
-/

namespace A183361.P10835076789998413909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183362 (A374010 (n + 1)).toNat

end

end A183361.P10835076789998413909

/-!
# A183362: T(n,k)=One quarter the number of nXk 1..4 arrays with no two neighbors of any element equal to each other.

The programs for A183362, there is no canonical definition to state claims against.
-/

/-! ## A183362.P8796388832601656825

`A348273(∏{d}[A305482(n+1), #])`
-/

namespace A183362.P8796388832601656825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305482 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348273 (∏ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A183362.P8796388832601656825

/-! ## A183362.P10968267034371130754

`A029935(A202047(n+1)^A063062(n))`
-/

namespace A183362.P10968267034371130754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029935 (SequenceMachineLib.roundAway ((A202047 (n + 1) : ℚ) ^ (A063062 n : ℤ))).toNat

end

end A183362.P10968267034371130754

/-! ## A183362.P3903421508770401600

`A166632(A202047(n+1)^A063062(n))`
-/

namespace A183362.P3903421508770401600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166632 (SequenceMachineLib.roundAway ((A202047 (n + 1) : ℚ) ^ (A063062 n : ℤ))).toNat

end

end A183362.P3903421508770401600

/-!
# A183363: Number of n X n binary arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183363, there is no canonical definition to state claims against.
-/

/-! ## A183363.P9128809808044508946

`A183368(∑[4*n]+1)`
-/

namespace A183363.P9128809808044508946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183363.P9128809808044508946

/-! ## A183363.P12333221693174449353

`record[A183368(Δ[A235355(n)])]`
-/

namespace A183363.P12333221693174449353
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183363.P12333221693174449353

/-! ## A183363.P16012007423936518243

`record[A183368(A001844(col(n)))]`
-/

namespace A183363.P16012007423936518243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (A001844 (SequenceMachineLib.triCol n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183363.P16012007423936518243

/-! ## A183363.P12612864324325488282

`record[A183368(A330613(n+1))]`
-/

namespace A183363.P12612864324325488282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183363.P12612864324325488282

/-!
# A183364: Number of n X 2 binary arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183364, the canonical program `A183364.P10332759466481000777` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183364 has offset 1).

The definition of A183364 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 312 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183364.P7661693652325741486

`ogf((2-x-x^2-6x^4-6x^5-2x^6+x^8+x^9)/(1-2x-x^3+4x^6+3x^7-x^10))`
-/

namespace A183364.P7661693652325741486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -1, 0, -6, -6, -2, 0, 1, 1] [1, -2, 0, -1, 0, 0, 4, 3, 0, 0, -1] n

end

end A183364.P7661693652325741486

namespace A183364

/-- `ogf((2-x-x^2-6x^4-6x^5-2x^6+x^8+x^9)/(1-2x-x^3+4x^6+3x^7-x^10))` -/
def P7661693652325741486.Spec : Prop :=
  ∀ n, P7661693652325741486.a n = A183364 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7661693652325741486.correct : P7661693652325741486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183364, Nat.add_sub_cancel, A183364.P7661693652325741486.a, A183364.P10332759466481000777.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183364

/-! ## A183364.P10332759466481000777

`2*a(n-1)+a(n-3)-4*a(n-6)-3*a(n-7)+a(n-10)` with `a(0)=2, a(1)=3, a(2)=5, a(3)=12, a(4)=21, a(5)=41, a(6)=84, a(7)=171, a(8)=355, a(9)=732`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183364

/-- `2*a(n-1)+a(n-3)-4*a(n-6)-3*a(n-7)+a(n-10)` -/
def P10332759466481000777.Spec : Prop :=
  ∀ n, P10332759466481000777.a n = A183364 (n + 1)

theorem P10332759466481000777.correct : P10332759466481000777.Spec := by
  intro n
  simp only [A183364, Nat.add_sub_cancel]

end A183364

/-! ## A183364.P3609685976160680508

`A183368(∑[n+1]+2)`
-/

namespace A183364.P3609685976160680508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183364.P3609685976160680508

namespace A183364

/-- `A183368(∑[n+1]+2)` -/
def P3609685976160680508.Spec : Prop :=
  ∀ n, P3609685976160680508.a n = A183364 (n + 1)

end A183364

/-! ## A183364.P17851488604600721785

`record[gcd(2*col(n), A183368(n+2))]`
-/

namespace A183364.P17851488604600721785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * SequenceMachineLib.triCol n : ℤ) (A183368 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183364.P17851488604600721785

namespace A183364

/-- `record[gcd(2*col(n), A183368(n+2))]` -/
def P17851488604600721785.Spec : Prop :=
  ∀ n, (P17851488604600721785.a n : ℤ) = A183364 (n + 1)

end A183364

/-! ## A183364.P4591956428453149618

`record[A183368(A101881(n)+3)]`
-/

namespace A183364.P4591956428453149618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (A101881 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183364.P4591956428453149618

namespace A183364

/-- `record[A183368(A101881(n)+3)]` -/
def P4591956428453149618.Spec : Prop :=
  ∀ n, P4591956428453149618.a n = A183364 (n + 1)

end A183364

/-!
# A183365: Number of nX3 binary arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183365, there is no canonical definition to state claims against.
-/

/-! ## A183365.P12346549009468476984

`A183368(∑[n+2]+4)`
-/

namespace A183365.P12346549009468476984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183365.P12346549009468476984

/-! ## A183365.P10556715356168766916

`record[A183368(n+4)/A038255(n)]`
-/

namespace A183365.P10556715356168766916
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183368 (n + 4) : ℚ) / (A038255 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183365.P10556715356168766916

/-! ## A183365.P8645978923595826176

`record[gcd(A183368(n+3), A213177(n))]`
-/

namespace A183365.P8645978923595826176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183368 (n + 3)) (A213177 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183365.P8645978923595826176

/-!
# A183366: Number of n X 4 binary arrays with no element equal to the sum modulo 3 of its horizontal and vertical neighbors.

The programs for A183366, there is no canonical definition to state claims against.
-/

/-! ## A183366.P17492946606406219475

`A183368(∑[n+3]+7)`
-/

namespace A183366.P17492946606406219475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183366.P17492946606406219475

/-! ## A183366.P18014245627906545488

`record[A183368(n+5)/A038255(n)]`
-/

namespace A183366.P18014245627906545488
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183368 (n + 5) : ℚ) / (A038255 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183366.P18014245627906545488

/-!
# A183367: Number of nX5 binary arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183367, there is no canonical definition to state claims against.
-/

/-! ## A183367.P8015081703909570480

`A183368(A167499(n+3))`
-/

namespace A183367.P8015081703909570480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (A167499 (n + 3)).toNat

end

end A183367.P8015081703909570480

/-! ## A183367.P8684547914189690541

`A183368(A374005(n+1))`
-/

namespace A183367.P8684547914189690541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183368 (A374005 (n + 1)).toNat

end

end A183367.P8684547914189690541

/-!
# A183368: T(n,k)=Number of nXk binary arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183368, there is no canonical definition to state claims against.
-/

/-! ## A183368.P5445402929310329295

`A134914(A208960(n+1))`
-/

namespace A183368.P5445402929310329295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134914 (A208960 (n + 1)).toNat

end

end A183368.P5445402929310329295

/-! ## A183368.P13344447957588248345

`A048766(A208960(n+1)-1)+1`
-/

namespace A183368.P13344447957588248345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A208960 (n + 1) - 1).toNat + 1

end

end A183368.P13344447957588248345

/-!
# A183369: Number of n X n binary arrays with no element equal to the mod 3 sum of its diagonal and antidiagonal neighbors.

The programs for A183369, there is no canonical definition to state claims against.
-/

/-! ## A183369.P1028617099345945890

`A183374(∑[4*n]+1)`
-/

namespace A183369.P1028617099345945890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183369.P1028617099345945890

/-! ## A183369.P5918919223030814641

`record[A003982(n)*A183374(n+1)]`
-/

namespace A183369.P5918919223030814641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183374 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183369.P5918919223030814641

/-! ## A183369.P8810176361799877134

`record[gcd(A003987(n), A183374(n+1))]`
-/

namespace A183369.P8810176361799877134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A183374 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183369.P8810176361799877134

/-!
# A183370: Number of nX3 binary arrays with no element equal to the mod 3 sum of its diagonal and antidiagonal neighbors.

The programs for A183370, there is no canonical definition to state claims against.
-/

/-! ## A183370.P319067373024492530

`A183374(∑[n+2]+4)`
-/

namespace A183370.P319067373024492530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183370.P319067373024492530

/-! ## A183370.P246360190220998632

`record[A183374(n+4)/A038255(n)]`
-/

namespace A183370.P246360190220998632
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183374 (n + 4) : ℚ) / (A038255 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183370.P246360190220998632

/-! ## A183370.P3838355204963271117

`record[gcd(A183374(n+1), A303913(n))]`
-/

namespace A183370.P3838355204963271117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183374 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183370.P3838355204963271117

/-!
# A183371: Number of nX4 binary arrays with no element equal to the mod 3 sum of its diagonal and antidiagonal neighbors.

The programs for A183371, there is no canonical definition to state claims against.
-/

/-! ## A183371.P15743105224583103085

`A183374(A145018(n+4))`
-/

namespace A183371.P15743105224583103085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (A145018 (n + 4)).toNat

end

end A183371.P15743105224583103085

/-! ## A183371.P3026710880365226220

`A183374(A141214(n+1))`
-/

namespace A183371.P3026710880365226220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (A141214 (n + 1)).toNat

end

end A183371.P3026710880365226220

/-!
# A183372: Number of nX5 binary arrays with no element equal to the mod 3 sum of its diagonal and antidiagonal neighbors.

The programs for A183372, there is no canonical definition to state claims against.
-/

/-! ## A183372.P16742789544788068228

`A183374(A167499(n+3))`
-/

namespace A183372.P16742789544788068228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (A167499 (n + 3)).toNat

end

end A183372.P16742789544788068228

/-! ## A183372.P3638519257428699456

`A183374(A374005(n+1))`
-/

namespace A183372.P3638519257428699456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (A374005 (n + 1)).toNat

end

end A183372.P3638519257428699456

/-!
# A183373: Number of nX6 binary arrays with no element equal to the mod 3 sum of its diagonal and antidiagonal neighbors.

The programs for A183373, there is no canonical definition to state claims against.
-/

/-! ## A183373.P10949926858703361435

`A183374(A167487(n+4)-1)`
-/

namespace A183373.P10949926858703361435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (A167487 (n + 4) - 1).toNat

end

end A183373.P10949926858703361435

/-! ## A183373.P14742495257358128779

`A183374(A374007(n+1))`
-/

namespace A183373.P14742495257358128779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183374 (A374007 (n + 1)).toNat

end

end A183373.P14742495257358128779

/-!
# A183374: T(n,k)=Number of nXk binary arrays with no element equal to the mod 3 sum of its diagonal and antidiagonal neighbors.

The programs for A183374, there is no canonical definition to state claims against.
-/

/-! ## A183374.P16482692763782907725

`∑{digits}[A095399(A022166(n)), #]`
-/

namespace A183374.P16482692763782907725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095399 (A022166 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A183374.P16482692763782907725

/-! ## A183374.P11958474095416955867

`A025581(A166063(A008518(n)²))`
-/

namespace A183374.P11958474095416955867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A166063 (A008518 n ^ 2).toNat).toNat

end

end A183374.P11958474095416955867

/-! ## A183374.P10937760349787313091

`A062821(or(A176561(n), A296548(n)))`
-/

namespace A183374.P10937760349787313091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062821 (Int.lor (A176561 n) (A296548 n)).toNat

end

end A183374.P10937760349787313091

/-!
# A183375: Number of n X n binary arrays with no element equal to the mod 3 sum of its king-move neighbors.

The programs for A183375, there is no canonical definition to state claims against.
-/

/-! ## A183375.P18159155782019592744

`A183380(∑[4*n]+1)`
-/

namespace A183375.P18159155782019592744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183380 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183375.P18159155782019592744

/-!
# A183376: Number of nX3 binary arrays with no element equal to the mod 3 sum of its king-move neighbors.

The programs for A183376, there is no canonical definition to state claims against.
-/

/-! ## A183376.P8999855495351326344

`A183380(∑[n+2]+4)`
-/

namespace A183376.P8999855495351326344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183380 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183376.P8999855495351326344

/-!
# A183377: Number of nX4 binary arrays with no element equal to the mod 3 sum of its king-move neighbors.

The programs for A183377, there is no canonical definition to state claims against.
-/

/-! ## A183377.P8871949218313007582

`A183380(∑[n+3]+7)`
-/

namespace A183377.P8871949218313007582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183380 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183377.P8871949218313007582

/-!
# A183378: Number of nX5 binary arrays with no element equal to the mod 3 sum of its king-move neighbors.

The programs for A183378, there is no canonical definition to state claims against.
-/

/-! ## A183378.P9855607970443830792

`A183380(A374005(n+1))`
-/

namespace A183378.P9855607970443830792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183380 (A374005 (n + 1)).toNat

end

end A183378.P9855607970443830792

/-!
# A183379: Number of nX6 binary arrays with no element equal to the mod 3 sum of its king-move neighbors.

The programs for A183379, there is no canonical definition to state claims against.
-/

/-! ## A183379.P10097096759129856643

`A183380(A374007(n+1))`
-/

namespace A183379.P10097096759129856643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183380 (A374007 (n + 1)).toNat

end

end A183379.P10097096759129856643

/-!
# A183381: Half the number of n X n binary arrays with no element equal to a strict majority of its king-move neighbors.

The programs for A183381, there is no canonical definition to state claims against.
-/

/-! ## A183381.P915105589989569784

`A183386(∑[4*n]+1)`
-/

namespace A183381.P915105589989569784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183386 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183381.P915105589989569784

/-! ## A183381.P17052706228436994961

`record[A183386(A330613(n+1))]`
-/

namespace A183381.P17052706228436994961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183386 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183381.P17052706228436994961

/-! ## A183381.P9247713936213356215

`record[A003982(n)*A183386(n+1)]`
-/

namespace A183381.P9247713936213356215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183386 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183381.P9247713936213356215

/-! ## A183381.P9236417578582622570

`record[gcd(A049581(n), A183386(n+1))]`
-/

namespace A183381.P9236417578582622570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A183386 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183381.P9236417578582622570

/-!
# A183382: Half the number of n X 3 binary arrays with no element equal to a strict majority of its king-move neighbors.

The programs for A183382, the canonical program `A183382.P14577468749647141619` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183382 has offset 1).

The definition of A183382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 224 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183382.P14577468749647141619

`ogf((1+x-5x^2-x^3+x^5+x^6+9x^7-3x^8-2x^10)/(1-4x+4x^2-6x^3+13x^4-3x^5+2x^6-6x^7-4x^8-5x^9+4x^10+2x^11))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183382

/-- `ogf((1+x-5x^2-x^3+x^5+x^6+9x^7-3x^8-2x^10)/(1-4x+4x^2-6x^3+13x^4-3x^5+2x^6-6x^7-4x^8-5x^9+4x^10+2x^11))` -/
def P14577468749647141619.Spec : Prop :=
  ∀ n, P14577468749647141619.a n = A183382 (n + 1)

theorem P14577468749647141619.correct : P14577468749647141619.Spec := by
  intro n
  simp only [A183382, Nat.add_sub_cancel]

end A183382

/-! ## A183382.P10230178426289566198

`A183386(∑[n+2]+4)`
-/

namespace A183382.P10230178426289566198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183386 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183382.P10230178426289566198

namespace A183382

/-- `A183386(∑[n+2]+4)` -/
def P10230178426289566198.Spec : Prop :=
  ∀ n, P10230178426289566198.a n = A183382 (n + 1)

end A183382

/-! ## A183382.P12785012026765529397

`record[A010054(n)*A183386(n+3)]`
-/

namespace A183382.P12785012026765529397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183386 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183382.P12785012026765529397

namespace A183382

/-- `record[A010054(n)*A183386(n+3)]` -/
def P12785012026765529397.Spec : Prop :=
  ∀ n, P12785012026765529397.a n = A183382 (n + 1)

end A183382

/-!
# A183383: Half the number of nX4 binary arrays with no element equal to a strict majority of its king-move neighbors.

The programs for A183383, there is no canonical definition to state claims against.
-/

/-! ## A183383.P9726053799581418430

`A183386(∑[n+3]+7)`
-/

namespace A183383.P9726053799581418430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183386 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183383.P9726053799581418430

/-!
# A183384: Half the number of nX5 binary arrays with no element equal to a strict majority of its king-move neighbors.

The programs for A183384, there is no canonical definition to state claims against.
-/

/-! ## A183384.P5749651252107084116

`A183386(A374005(n+1))`
-/

namespace A183384.P5749651252107084116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183386 (A374005 (n + 1)).toNat

end

end A183384.P5749651252107084116

/-!
# A183385: Half the number of nX6 binary arrays with no element equal to a strict majority of its king-move neighbors.

The programs for A183385, there is no canonical definition to state claims against.
-/

/-! ## A183385.P3913087697894202019

`A183386(C(n+7, 2)-n)`
-/

namespace A183385.P3913087697894202019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183386 (Nat.choose (n + 7) 2 - n)

end

end A183385.P3913087697894202019

/-!
# A183386: T(n,k)=Half the number of nXk binary arrays with no element equal to a strict majority of its king-move neighbors.

The programs for A183386, there is no canonical definition to state claims against.
-/

/-! ## A183386.P4652159518713383458

`A000523(or(2, A203022(n+1)))`
-/

namespace A183386.P4652159518713383458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (Int.lor 2 (A203022 (n + 1))).toNat

end

end A183386.P4652159518713383458

/-! ## A183386.P2905138312526992035

`A087845(A082355(A267644(n+1)))`
-/

namespace A183386.P2905138312526992035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087845 (A082355 (A267644 (n + 1)).toNat).toNat

end

end A183386.P2905138312526992035

/-! ## A183386.P12342150966043004798

`or(A003982(n), A196383(A055372(n)))`
-/

namespace A183386.P12342150966043004798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003982 n) (A196383 (A055372 n).toNat)

end

end A183386.P12342150966043004798

/-! ## A183386.P3747255488976536007

`or(A196383(A055372(n)), A288318(n+1))`
-/

namespace A183386.P3747255488976536007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A196383 (A055372 n).toNat) (A288318 (n + 1))

end

end A183386.P3747255488976536007

/-!
# A183387: Half the number of n X n binary arrays with no element unequal to a strict majority of its king-move neighbors.

The programs for A183387, there is no canonical definition to state claims against.
-/

/-! ## A183387.P17066071096682566438

`A183391(∑[4*n]+1)`
-/

namespace A183387.P17066071096682566438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183391 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183387.P17066071096682566438

/-! ## A183387.P871630501533678915

`A130454(A002717(n))`
-/

namespace A183387.P871630501533678915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130454 (A002717 n).toNat

end

end A183387.P871630501533678915

/-!
# A183388: Half the number of n X 4 binary arrays with no element unequal to a strict majority of its king-move neighbors.

The programs for A183388, the canonical program `A183388.P17801298720662078855` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183388 has offset 1).

The definition of A183388 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 303 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183388.P17801298720662078855

`ogf((2-2x-6x^2-2x^3+6x^4+8x^5+8x^6+4x^7-4x^8)/(1-2x-2x^2+x^3+4x^4+3x^5+x^6+x^7-2x^8))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183388

/-- `ogf((2-2x-6x^2-2x^3+6x^4+8x^5+8x^6+4x^7-4x^8)/(1-2x-2x^2+x^3+4x^4+3x^5+x^6+x^7-2x^8))` -/
def P17801298720662078855.Spec : Prop :=
  ∀ n, P17801298720662078855.a n = A183388 (n + 1)

theorem P17801298720662078855.correct : P17801298720662078855.Spec := by
  intro n
  simp only [A183388, Nat.add_sub_cancel]

end A183388

/-! ## A183388.P13928435874239043040

`A183391(∑[n+3]+7)`
-/

namespace A183388.P13928435874239043040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183391 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183388.P13928435874239043040

namespace A183388

/-- `A183391(∑[n+3]+7)` -/
def P13928435874239043040.Spec : Prop :=
  ∀ n, P13928435874239043040.a n = A183388 (n + 1)

end A183388

/-!
# A183389: Half the number of n X 5 binary arrays with no element unequal to a strict majority of its king-move neighbors.

The programs for A183389, the canonical program `A183389.P13630486676731307459` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183389 has offset 1).

The definition of A183389 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183389.P13630486676731307459

`ogf((3-3x-18x^2-x^3+35x^4+21x^5-5x^6+31x^7+6x^8-31x^9+3x^10+3x^11)/(1-2x-5x^2+4x^3+11x^4+3x^5-4x^6+8x^7-10x^9+2x^10+x^11))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183389

/-- `ogf((3-3x-18x^2-x^3+35x^4+21x^5-5x^6+31x^7+6x^8-31x^9+3x^10+3x^11)/(1-2x-5x^2+4x^3+11x^4+3x^5-4x^6+8x^7-10x^9+2x^10+x^11))` -/
def P13630486676731307459.Spec : Prop :=
  ∀ n, P13630486676731307459.a n = A183389 (n + 1)

theorem P13630486676731307459.correct : P13630486676731307459.Spec := by
  intro n
  simp only [A183389, Nat.add_sub_cancel]

end A183389

/-! ## A183389.P5800375281036353540

`A183391(A374005(n+1))`
-/

namespace A183389.P5800375281036353540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183391 (A374005 (n + 1)).toNat

end

end A183389.P5800375281036353540

namespace A183389

/-- `A183391(A374005(n+1))` -/
def P5800375281036353540.Spec : Prop :=
  ∀ n, P5800375281036353540.a n = A183389 (n + 1)

end A183389

/-!
# A183390: Half the number of nX6 binary arrays with no element unequal to a strict majority of its king-move neighbors.

The programs for A183390, there is no canonical definition to state claims against.
-/

/-! ## A183390.P1112572023418566701

`A183391(∑[n+5]+16)`
-/

namespace A183390.P1112572023418566701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183391 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A183390.P1112572023418566701

/-! ## A183390.P4677497324449873497

`A145284(a(n-1))` with `a(0)=5, a(1)=5, a(2)=5`
-/

namespace A183390.P4677497324449873497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 5, 5] fun n a =>
  A145284 (a (n - 1)).toNat

end

end A183390.P4677497324449873497

/-!
# A183391: T(n,k)=Half the number of nXk binary arrays with no element unequal to a strict majority of its king-move neighbors.

The programs for A183391, there is no canonical definition to state claims against.
-/

/-! ## A183391.P8477590683249877481

`∏{e}[A003961(A232646(n+1)), A000045(#)]`
-/

namespace A183391.P8477590683249877481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A232646 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000045 (Nat.factorization (f1 n).natAbs p)

end

end A183391.P8477590683249877481

/-! ## A183391.P17773961268981080158

`∏{e}[A003961(A232646(n+1)), A005627(#)]`
-/

namespace A183391.P17773961268981080158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A232646 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A005627 (Nat.factorization (f1 n).natAbs p)

end

end A183391.P17773961268981080158

/-! ## A183391.P6464702710936749326

`∏{e}[A332818(A036565(n)), A000045(#)]`
-/

namespace A183391.P6464702710936749326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332818 (A036565 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000045 (Nat.factorization (f1 n).natAbs p)

end

end A183391.P6464702710936749326

/-! ## A183391.P1830975873258860600

`∏{e}[A332818(A036565(n)), A005627(#)]`
-/

namespace A183391.P1830975873258860600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332818 (A036565 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A005627 (Nat.factorization (f1 n).natAbs p)

end

end A183391.P1830975873258860600

/-! ## A183391.P192059438552899928

`A121649(A087061(n)%A121655(n+1))`
-/

namespace A183391.P192059438552899928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121649 (Int.tmod (A087061 n) (A121655 (n + 1))).toNat

end

end A183391.P192059438552899928

/-!
# A183392: Half the number of n X n binary arrays with no element equal to a strict majority of its knight-move neighbors.

The programs for A183392, there is no canonical definition to state claims against.
-/

/-! ## A183392.P2982283007063148876

`A183397(∑[4*n]+1)`
-/

namespace A183392.P2982283007063148876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183392.P2982283007063148876

/-! ## A183392.P12548042772170364237

`record[A003982(n)*A183397(n+1)]`
-/

namespace A183392.P12548042772170364237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183397 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183392.P12548042772170364237

/-! ## A183392.P11209178148465661616

`record[gcd(A183397(n+1), A335452(2*n+1))]`
-/

namespace A183392.P11209178148465661616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183397 (n + 1)) (A335452 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183392.P11209178148465661616

/-!
# A183393: Half the number of n X 2 binary arrays with no element equal to a strict majority of its knight-move neighbors.

The programs for A183393, the canonical program `A183393.P14711642637259708940` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183393 has offset 1).

The definition of A183393 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183393.P14711642637259708940

`ogf((2+2x-10x^2-4x^3-40x^4-28x^5+26x^6+38x^7-2x^8+16x^9-8x^10)/(1-3x+3x^2-6x^3+6x^5-3x^6+3x^7-x^8))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183393

/-- `ogf((2+2x-10x^2-4x^3-40x^4-28x^5+26x^6+38x^7-2x^8+16x^9-8x^10)/(1-3x+3x^2-6x^3+6x^5-3x^6+3x^7-x^8))` -/
def P14711642637259708940.Spec : Prop :=
  ∀ n, P14711642637259708940.a n = A183393 (n + 1)

theorem P14711642637259708940.correct : P14711642637259708940.Spec := by
  intro n
  simp only [A183393, Nat.add_sub_cancel]

end A183393

/-! ## A183393.P719055807042998

`A183397(∑[n+1]+2)`
-/

namespace A183393.P719055807042998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183393.P719055807042998

namespace A183393

/-- `A183397(∑[n+1]+2)` -/
def P719055807042998.Spec : Prop :=
  ∀ n, P719055807042998.a n = A183393 (n + 1)

end A183393

/-! ## A183393.P11244885245409624720

`A117973(A172011(n))`
-/

namespace A183393.P11244885245409624720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117973 (A172011 n).toNat

end

end A183393.P11244885245409624720

namespace A183393

/-- `A117973(A172011(n))` -/
def P11244885245409624720.Spec : Prop :=
  ∀ n, P11244885245409624720.a n = A183393 (n + 1)

end A183393

/-! ## A183393.P13834719622237904065

`A069177(A214532(n+1))`
-/

namespace A183393.P13834719622237904065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069177 (A214532 (n + 1)).toNat

end

end A183393.P13834719622237904065

namespace A183393

/-- `A069177(A214532(n+1))` -/
def P13834719622237904065.Spec : Prop :=
  ∀ n, P13834719622237904065.a n = A183393 (n + 1)

end A183393

/-!
# A183394: Half the number of nX3 binary arrays with no element equal to a strict majority of its knight-move neighbors.

The programs for A183394, there is no canonical definition to state claims against.
-/

/-! ## A183394.P17889901390902317662

`A183397(∑[n+2]+4)`
-/

namespace A183394.P17889901390902317662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183394.P17889901390902317662

/-! ## A183394.P14038879154677909315

`record[A183397(n+4)/A001497(n)]`
-/

namespace A183394.P14038879154677909315
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183397 (n + 4) : ℚ) / (A001497 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183394.P14038879154677909315

/-!
# A183395: Half the number of nX4 binary arrays with no element equal to a strict majority of its knight-move neighbors.

The programs for A183395, there is no canonical definition to state claims against.
-/

/-! ## A183395.P4782431560112084889

`A183397(A141214(n)+7)`
-/

namespace A183395.P4782431560112084889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (A141214 n + 7).toNat

end

end A183395.P4782431560112084889

/-! ## A183395.P2318032760248783161

`A183397(A141214(n+1))`
-/

namespace A183395.P2318032760248783161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (A141214 (n + 1)).toNat

end

end A183395.P2318032760248783161

/-!
# A183396: Half the number of nX5 binary arrays with no element equal to a strict majority of its knight-move neighbors.

The programs for A183396, there is no canonical definition to state claims against.
-/

/-! ## A183396.P13411049507129054766

`A183397(A155212(n)+13)`
-/

namespace A183396.P13411049507129054766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (A155212 n + 13).toNat

end

end A183396.P13411049507129054766

/-! ## A183396.P741202575687405095

`A183397(A374005(n+1))`
-/

namespace A183396.P741202575687405095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183397 (A374005 (n + 1)).toNat

end

end A183396.P741202575687405095

/-!
# A183398: Half the number of n X n binary arrays with no element equal to a strict majority of its diagonal and antidiagonal neighbors.

The programs for A183398, there is no canonical definition to state claims against.
-/

/-! ## A183398.P16539505585120463

`A183402((n+1)²+n²)`
-/

namespace A183398.P16539505585120463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183402 ((n + 1) ^ 2 + n ^ 2)

end

end A183398.P16539505585120463

/-! ## A183398.P5506776057392947623

`record[gcd(A183402(n+1), A204016(n+1))]`
-/

namespace A183398.P5506776057392947623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183402 (n + 1)) (A204016 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183398.P5506776057392947623

/-!
# A183399: Half the number of n X 3 binary arrays with no element equal to a strict majority of its diagonal and antidiagonal neighbors.

The programs for A183399, the canonical program `A183399.P18388129241839596888` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183399 has offset 1).

The definition of A183399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183399.P18388129241839596888

`ogf((4-18x-4x^2+94x^3-64x^4-152x^5+180x^6-80x^8+32x^9)/(1-5x+23x^3-15x^4-40x^5+46x^6-20x^8+8x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183399

/-- `ogf((4-18x-4x^2+94x^3-64x^4-152x^5+180x^6-80x^8+32x^9)/(1-5x+23x^3-15x^4-40x^5+46x^6-20x^8+8x^9))` -/
def P18388129241839596888.Spec : Prop :=
  ∀ n, P18388129241839596888.a n = A183399 (n + 1)

theorem P18388129241839596888.correct : P18388129241839596888.Spec := by
  intro n
  simp only [A183399, Nat.add_sub_cancel]

end A183399

/-! ## A183399.P16028147494873600921

`A183402(∑[n+2]+4)`
-/

namespace A183399.P16028147494873600921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183402 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183399.P16028147494873600921

namespace A183399

/-- `A183402(∑[n+2]+4)` -/
def P16028147494873600921.Spec : Prop :=
  ∀ n, P16028147494873600921.a n = A183399 (n + 1)

end A183399

