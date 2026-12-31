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
import Seq.B000.C035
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
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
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
import Tactics.Generated.bitwise_constants
import Tactics.Generated.bitwise_constants_references
import Tactics.Generated.induction_first_order
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_norm_num
import Tactics.Generated.unfold_ring
import Tactics.generating_function
import Tactics.recursion_induction_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A276803: Semiprimes k such that the concatenation of its prime factors is prime.

The programs for A276803, there is no canonical definition to state claims against.
-/

/-! ## A276803.P16125024915021828640

`filter[A046411(n+1), A064911(#)]`
-/

namespace A276803.P16125024915021828640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A276803.P16125024915021828640

/-! ## A276803.P11175605259662451125

`filter[A046411(1+n), A101040(#)]`
-/

namespace A276803.P11175605259662451125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A276803.P11175605259662451125

/-! ## A276803.P11694847342685134144

`filter[A046411(1+n), A280710(#)]`
-/

namespace A276803.P11694847342685134144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A276803.P11694847342685134144

/-! ## A276803.P7055786703642212576

`filter[A046411(n+1), A353471(#)]`
-/

namespace A276803.P7055786703642212576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A276803.P7055786703642212576

/-! ## A276803.P3111513336962027673

`filter[A046411(n+1), A353788(#)]`
-/

namespace A276803.P3111513336962027673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353788 (f1 j).toNat = 1) n)

end

end A276803.P3111513336962027673

/-! ## A276803.P18242094787020653618

`filter[A046411(n+1), A353799(#)]`
-/

namespace A276803.P18242094787020653618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353799 (f1 j).toNat = 1) n)

end

end A276803.P18242094787020653618

/-! ## A276803.P9080185909817931402

`filter[A046411(n+1), A354927(#)]`
-/

namespace A276803.P9080185909817931402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A276803.P9080185909817931402

/-! ## A276803.P12083332414393419114

`∩[A001358(n+1), A046411(n+1)]`
-/

namespace A276803.P12083332414393419114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P12083332414393419114

/-! ## A276803.P7829623778607946081

`∩[A006881(n+1), A046411(n+1)]`
-/

namespace A276803.P7829623778607946081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P7829623778607946081

/-! ## A276803.P6589187825650840542

`∩[A046411(n+1), A068993(n+1)]`
-/

namespace A276803.P6589187825650840542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P6589187825650840542

/-! ## A276803.P17474589178488580534

`∩[A046411(n+1), A161918(n+1)]`
-/

namespace A276803.P17474589178488580534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P17474589178488580534

/-! ## A276803.P2106591640003811447

`∩[A030513(n+1), A046411(n+1)]`
-/

namespace A276803.P2106591640003811447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P2106591640003811447

/-! ## A276803.P12722870532593869944

`∩[A007422(n+1), A046411(n+1)]`
-/

namespace A276803.P12722870532593869944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P12722870532593869944

/-! ## A276803.P16767656928495951669

`∩[A046411(n+1), A176540(n+1)]`
-/

namespace A276803.P16767656928495951669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P16767656928495951669

/-! ## A276803.P1934340083536485599

`∩[eq[2, A050379(n+1)]+1, A046411(n+1)]`
-/

namespace A276803.P1934340083536485599
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050379 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A276803.P1934340083536485599

/-! ## A276803.P12800225025301671332

`∩[A046411(n+1), A083681(n+1)-A083682(n+1)]`
-/

namespace A276803.P12800225025301671332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083681 (n + 1) - A083682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P12800225025301671332

/-! ## A276803.P1418409330395952256

`∩[A046411(n+1), A323644(n+1)]`
-/

namespace A276803.P1418409330395952256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046411 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276803.P1418409330395952256

/-! ## A276803.P8284822090498853399

`filter[A343027(n+1), A064911(#)]`
-/

namespace A276803.P8284822090498853399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A276803.P8284822090498853399

/-! ## A276803.P4804516102934725862

`filter[A343027(n+1), A280710(#)]`
-/

namespace A276803.P4804516102934725862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A276803.P4804516102934725862

/-! ## A276803.P11881015178371130608

`filter[A343027(n+1), A354927(#)]`
-/

namespace A276803.P11881015178371130608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A276803.P11881015178371130608

/-!
# A276804: Second column T[.,2] of array T = A255483: T[0,j] = prime(j), T[i+1,j] = T[i,j]*T[i,j+1]/gcd(T[i,j],T[i,j+1])^2, i >= 0, j >= 1.

The programs for A276804, there is no canonical definition to state claims against.
-/

/-! ## A276804.P8996775439196819011

`A003961(A123098(n))`
-/

namespace A276804.P8996775439196819011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A123098 n).toNat

end

end A276804.P8996775439196819011

/-! ## A276804.P16990116601913762826

`A277809(∑[n+2])`
-/

namespace A276804.P16990116601913762826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277809 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A276804.P16990116601913762826

/-! ## A276804.P2220309409248988063

`A277810(∑[n+1]+2)`
-/

namespace A276804.P2220309409248988063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277810 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A276804.P2220309409248988063

/-! ## A276804.P2010805550555948572

`A255483(∑[n+2]-1)`
-/

namespace A276804.P2010805550555948572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255483 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A276804.P2010805550555948572

/-! ## A276804.P2860320819409543992

`A276578(∑[n+1]+1)`
-/

namespace A276804.P2860320819409543992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276578 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A276804.P2860320819409543992

/-!
# A276805: a(n) = numerator((n^2 + 3*n + 2)/n^3).

The programs for A276805, the canonical program `A276805.P12603908147871309293` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276805 has offset 1).

The definition of A276805 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276805.P12603908147871309293

`a(n-8)*((n+1)²+3*(n+1)+2)/((n+1)²-13*(n+1)+42)` with `a(0)=6, a(1)=3, a(2)=20, a(3)=15, a(4)=42, a(5)=7, a(6)=72, a(7)=45`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276805

/-- `a(n-8)*((n+1)²+3*(n+1)+2)/((n+1)²-13*(n+1)+42)` -/
def P12603908147871309293.Spec : Prop :=
  ∀ n, P12603908147871309293.a n = (A276805 (n + 1) : ℚ)

end A276805

/-! ## A276805.P11542646211145161048

`(n+2)*lcm(8, n+3)/8`
-/

namespace A276805.P11542646211145161048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((Nat.lcm 8 (n + 3) : ℚ) / 8)

end

end A276805.P11542646211145161048

namespace A276805

/-- `(n+2)*lcm(8, n+3)/8` -/
def P11542646211145161048.Spec : Prop :=
  ∀ n, P11542646211145161048.a n = (A276805 (n + 1) : ℚ)

end A276805

/-! ## A276805.P892982336483904130

`(n+2)*(n+3)/gcd(8, n+3)`
-/

namespace A276805.P892982336483904130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((n + 3 : ℚ) / (Nat.gcd 8 (n + 3) : ℚ))

end

end A276805.P892982336483904130

namespace A276805

/-- `(n+2)*(n+3)/gcd(8, n+3)` -/
def P892982336483904130.Spec : Prop :=
  ∀ n, P892982336483904130.a n = (A276805 (n + 1) : ℚ)

end A276805

/-! ## A276805.P2299215452682919597

`A045896(n+1)/gcd((n+1)², A045896(n+1))`
-/

namespace A276805.P2299215452682919597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045896 (n + 1) : ℚ) / (Int.gcd ((n + 1) ^ 2 : ℤ) (A045896 (n + 1)) : ℚ)

end

end A276805.P2299215452682919597

namespace A276805

/-- `A045896(n+1)/gcd((n+1)², A045896(n+1))` -/
def P2299215452682919597.Spec : Prop :=
  ∀ n, P2299215452682919597.a n = (A276805 (n + 1) : ℚ)

end A276805

/-! ## A276805.P16266696565027679220

`(n+2)*A106609(n+3)`
-/

namespace A276805.P16266696565027679220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A106609 (n + 3)

end

end A276805.P16266696565027679220

namespace A276805

/-- `(n+2)*A106609(n+3)` -/
def P16266696565027679220.Spec : Prop :=
  ∀ n, P16266696565027679220.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P4533599484178786285

`A060819(A145051(n+2))*(n+2)`
-/

namespace A276805.P4533599484178786285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (A145051 (n + 2)).toNat * (n + 2 : ℤ)

end

end A276805.P4533599484178786285

namespace A276805

/-- `A060819(A145051(n+2))*(n+2)` -/
def P4533599484178786285.Spec : Prop :=
  ∀ n, P4533599484178786285.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P167625108408581014

`(n+2)*A060819(A026741(n+3))`
-/

namespace A276805.P167625108408581014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A026741 (n + 3)).toNat

end

end A276805.P167625108408581014

namespace A276805

/-- `(n+2)*A060819(A026741(n+3))` -/
def P167625108408581014.Spec : Prop :=
  ∀ n, P167625108408581014.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P11698338915132955027

`(n+2)*A060819(A186646(n+3))`
-/

namespace A276805.P11698338915132955027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A186646 (n + 3)).toNat

end

end A276805.P11698338915132955027

namespace A276805

/-- `(n+2)*A060819(A186646(n+3))` -/
def P11698338915132955027.Spec : Prop :=
  ∀ n, P11698338915132955027.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P16570119955617028522

`lcm(n+2, A059616(n+3))`
-/

namespace A276805.P16570119955617028522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 2 : ℤ) (A059616 (n + 3))

end

end A276805.P16570119955617028522

namespace A276805

/-- `lcm(n+2, A059616(n+3))` -/
def P16570119955617028522.Spec : Prop :=
  ∀ n, (P16570119955617028522.a n : ℤ) = A276805 (n + 1)

end A276805

/-! ## A276805.P8042424048456228912

`(n+2)*(n+3)/A109011(n+3)`
-/

namespace A276805.P8042424048456228912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((n + 3 : ℚ) / (A109011 (n + 3) : ℚ))

end

end A276805.P8042424048456228912

namespace A276805

/-- `(n+2)*(n+3)/A109011(n+3)` -/
def P8042424048456228912.Spec : Prop :=
  ∀ n, P8042424048456228912.a n = (A276805 (n + 1) : ℚ)

end A276805

/-! ## A276805.P6417596818292509149

`(n+2)*A026741(A214392(n+3))`
-/

namespace A276805.P6417596818292509149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A026741 (A214392 (n + 3)).toNat

end

end A276805.P6417596818292509149

namespace A276805

/-- `(n+2)*A026741(A214392(n+3))` -/
def P6417596818292509149.Spec : Prop :=
  ∀ n, P6417596818292509149.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P3883133772711382780

`(n+2)*A060819(A062828(n+3))`
-/

namespace A276805.P3883133772711382780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A062828 (n + 3)).toNat

end

end A276805.P3883133772711382780

namespace A276805

/-- `(n+2)*A060819(A062828(n+3))` -/
def P3883133772711382780.Spec : Prop :=
  ∀ n, P3883133772711382780.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P16835405379443384273

`(n+2)*A060819(A060819(A022998(n+3)))`
-/

namespace A276805.P16835405379443384273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A060819 (A022998 (n + 3)).toNat).toNat

end

end A276805.P16835405379443384273

namespace A276805

/-- `(n+2)*A060819(A060819(A022998(n+3)))` -/
def P16835405379443384273.Spec : Prop :=
  ∀ n, P16835405379443384273.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P14898383224847967064

`(n+2)*A106617(2*(n+3))`
-/

namespace A276805.P14898383224847967064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A106617 (2 * (n + 3))

end

end A276805.P14898383224847967064

namespace A276805

/-- `(n+2)*A106617(2*(n+3))` -/
def P14898383224847967064.Spec : Prop :=
  ∀ n, P14898383224847967064.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P11193783715989361385

`(n+2)*A060819(A176743(n+1))`
-/

namespace A276805.P11193783715989361385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A176743 (n + 1)).toNat

end

end A276805.P11193783715989361385

namespace A276805

/-- `(n+2)*A060819(A176743(n+1))` -/
def P11193783715989361385.Spec : Prop :=
  ∀ n, P11193783715989361385.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P13117899068913925594

`(n+2)*A060819(A064680(n+3))`
-/

namespace A276805.P13117899068913925594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A064680 (n + 3)).toNat

end

end A276805.P13117899068913925594

namespace A276805

/-- `(n+2)*A060819(A064680(n+3))` -/
def P13117899068913925594.Spec : Prop :=
  ∀ n, P13117899068913925594.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P5182857835485398577

`(n+2)*A060819(A225975(n+3))`
-/

namespace A276805.P5182857835485398577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A225975 (n + 3)).toNat

end

end A276805.P5182857835485398577

namespace A276805

/-- `(n+2)*A060819(A225975(n+3))` -/
def P5182857835485398577.Spec : Prop :=
  ∀ n, P5182857835485398577.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P18106755799973826544

`(n+2)*A060819(A060819(2*(n+3)))`
-/

namespace A276805.P18106755799973826544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A060819 (A060819 (2 * (n + 3))).toNat

end

end A276805.P18106755799973826544

namespace A276805

/-- `(n+2)*A060819(A060819(2*(n+3)))` -/
def P18106755799973826544.Spec : Prop :=
  ∀ n, P18106755799973826544.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P7607636095989178194

`(n+2)*A070290(A109049(n+3))`
-/

namespace A276805.P7607636095989178194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A070290 (A109049 (n + 3)).toNat

end

end A276805.P7607636095989178194

namespace A276805

/-- `(n+2)*A070290(A109049(n+3))` -/
def P7607636095989178194.Spec : Prop :=
  ∀ n, P7607636095989178194.a n = A276805 (n + 1)

end A276805

/-! ## A276805.P17601105115231036326

`(n+2)*A070290(A205382(n+3))`
-/

namespace A276805.P17601105115231036326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A070290 (A205382 (n + 3)).toNat

end

end A276805.P17601105115231036326

namespace A276805

/-- `(n+2)*A070290(A205382(n+3))` -/
def P17601105115231036326.Spec : Prop :=
  ∀ n, P17601105115231036326.a n = A276805 (n + 1)

end A276805

/-!
# A276806: Height of the shortest binary factorization tree of n.

The programs for A276806, the canonical program `A276806.P17812229135786942267` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276806 has offset 1).

The definition of A276806 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276806.P14595924413709961824

`ceil(log2(∑{e}[abs(1-n)+2, #]))`
-/

namespace A276806.P14595924413709961824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℝ)⌉

end

end A276806.P14595924413709961824

namespace A276806

/-- `ceil(log2(∑{e}[abs(1-n)+2, #]))` -/
def P14595924413709961824.Spec : Prop :=
  ∀ n, P14595924413709961824.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P9539187035993628053

`ceil(log2(A086436(1+n)))`
-/

namespace A276806.P9539187035993628053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A086436 (1 + n) : ℝ)⌉

end

end A276806.P9539187035993628053

namespace A276806

/-- `ceil(log2(A086436(1+n)))` -/
def P9539187035993628053.Spec : Prop :=
  ∀ n, P9539187035993628053.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P5858184382687780568

`ceil(log(A084627(∑{e}[n+1, #])))`
-/

namespace A276806.P5858184382687780568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A084627 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℝ)⌉

end

end A276806.P5858184382687780568

namespace A276806

/-- `ceil(log(A084627(∑{e}[n+1, #])))` -/
def P5858184382687780568.Spec : Prop :=
  ∀ n, P5858184382687780568.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P4915289972421123169

`round(log2(A036467(∑{e}[n+1, #])))`
-/

namespace A276806.P4915289972421123169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A036467 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℝ))

end

end A276806.P4915289972421123169

namespace A276806

/-- `round(log2(A036467(∑{e}[n+1, #])))` -/
def P4915289972421123169.Spec : Prop :=
  ∀ n, P4915289972421123169.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P11590354882722230277

`ceil(log2(A001222(abs(1-n)+2)))`
-/

namespace A276806.P11590354882722230277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A001222 (|1 - (n : ℤ)| + 2).toNat : ℝ)⌉

end

end A276806.P11590354882722230277

namespace A276806

/-- `ceil(log2(A001222(abs(1-n)+2)))` -/
def P11590354882722230277.Spec : Prop :=
  ∀ n, P11590354882722230277.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P13824524497346119237

`∑{e}[2^∑{e}[n+1, #], A196050(#)]`
-/

namespace A276806.P13824524497346119237
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A196050 (Nat.factorization (f1 n) p)

end

end A276806.P13824524497346119237

namespace A276806

/-- `∑{e}[2^∑{e}[n+1, #], A196050(#)]` -/
def P13824524497346119237.Spec : Prop :=
  ∀ n, P13824524497346119237.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P2017795059343283095

`A029837(∑{e}[n+1, #]+floor(acot(n)))`
-/

namespace A276806.P2017795059343283095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat

end

end A276806.P2017795059343283095

namespace A276806

/-- `A029837(∑{e}[n+1, #]+floor(acot(n)))` -/
def P2017795059343283095.Spec : Prop :=
  ∀ n, P2017795059343283095.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P17812229135786942267

`A334097((A001222(n+1)+n)%(n+1)+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A276806

/-- `A334097((A001222(n+1)+n)%(n+1)+1)` -/
def P17812229135786942267.Spec : Prop :=
  ∀ n, P17812229135786942267.a n = A276806 (n + 1)

theorem P17812229135786942267.correct : P17812229135786942267.Spec := by
  intro n
  simp only [A276806, Nat.add_sub_cancel]

end A276806

/-! ## A276806.P2547225153053246066

`A286103(A252736(n+1)+∑{d}[A252736(n+1), #]+1)`
-/

namespace A276806.P2547225153053246066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286103 (A252736 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) + 1).toNat

end

end A276806.P2547225153053246066

namespace A276806

/-- `A286103(A252736(n+1)+∑{d}[A252736(n+1), #]+1)` -/
def P2547225153053246066.Spec : Prop :=
  ∀ n, P2547225153053246066.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P7173923773165730481

`ceil(log2(A006530(∑{e}[n+1, #]!)))`
-/

namespace A276806.P7173923773165730481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A006530 (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) : ℝ)⌉

end

end A276806.P7173923773165730481

namespace A276806

/-- `ceil(log2(A006530(∑{e}[n+1, #]!)))` -/
def P7173923773165730481.Spec : Prop :=
  ∀ n, P7173923773165730481.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P7174502987606591872

`ceil(log2(gcd(A001222(n+1), A048782(n+1))))`
-/

namespace A276806.P7174502987606591872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Int.gcd (A001222 (n + 1)) (A048782 (n + 1)) : ℝ)⌉

end

end A276806.P7174502987606591872

namespace A276806

/-- `ceil(log2(gcd(A001222(n+1), A048782(n+1))))` -/
def P7174502987606591872.Spec : Prop :=
  ∀ n, P7174502987606591872.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P10400812563882357375

`A008334(A130675(n+1))`
-/

namespace A276806.P10400812563882357375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008334 (A130675 (n + 1)).toNat

end

end A276806.P10400812563882357375

namespace A276806

/-- `A008334(A130675(n+1))` -/
def P10400812563882357375.Spec : Prop :=
  ∀ n, P10400812563882357375.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P1915620456309725202

`A109082(A001222(n+1)!)`
-/

namespace A276806.P1915620456309725202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109082 (Nat.factorial (A001222 (n + 1)).toNat)

end

end A276806.P1915620456309725202

namespace A276806

/-- `A109082(A001222(n+1)!)` -/
def P1915620456309725202.Spec : Prop :=
  ∀ n, P1915620456309725202.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P3055412597552624952

`A112758(A001222(n+1)!)`
-/

namespace A276806.P3055412597552624952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112758 (Nat.factorial (A001222 (n + 1)).toNat)

end

end A276806.P3055412597552624952

namespace A276806

/-- `A112758(A001222(n+1)!)` -/
def P3055412597552624952.Spec : Prop :=
  ∀ n, P3055412597552624952.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P10400551967463392388

`A156542(A001222(n+1)!)`
-/

namespace A276806.P10400551967463392388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (Nat.factorial (A001222 (n + 1)).toNat)

end

end A276806.P10400551967463392388

namespace A276806

/-- `A156542(A001222(n+1)!)` -/
def P10400551967463392388.Spec : Prop :=
  ∀ n, P10400551967463392388.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P7595688334263640844

`∑{e}[A023997(∑{e}[n+1, #]), #]`
-/

namespace A276806.P7595688334263640844
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023997 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A276806.P7595688334263640844

namespace A276806

/-- `∑{e}[A023997(∑{e}[n+1, #]), #]` -/
def P7595688334263640844.Spec : Prop :=
  ∀ n, (P7595688334263640844.a n : ℤ) = A276806 (n + 1)

end A276806

/-! ## A276806.P15713398565776664590

`A049087(A086568(n+1))`
-/

namespace A276806.P15713398565776664590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049087 (A086568 (n + 1)).toNat

end

end A276806.P15713398565776664590

namespace A276806

/-- `A049087(A086568(n+1))` -/
def P15713398565776664590.Spec : Prop :=
  ∀ n, P15713398565776664590.a n = A276806 (n + 1)

end A276806

/-! ## A276806.P12566183421238478537

`A087974(A001222(n+1)!)`
-/

namespace A276806.P12566183421238478537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087974 (Nat.factorial (A001222 (n + 1)).toNat)

end

end A276806.P12566183421238478537

namespace A276806

/-- `A087974(A001222(n+1)!)` -/
def P12566183421238478537.Spec : Prop :=
  ∀ n, P12566183421238478537.a n = A276806 (n + 1)

end A276806

/-!
# A276807: Number of solutions of the congruence y^2 == x^3 - x^2 - 4*x + 4 (mod p) as p runs through the primes.

The programs for A276807, there is no canonical definition to state claims against.
-/

/-! ## A276807.P17279173252530918544

`A000040(n+1)-A276847(A000040(n+1))`
-/

namespace A276807.P17279173252530918544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A276847 (A000040 (n + 1)).toNat

end

end A276807.P17279173252530918544

/-! ## A276807.P8258593490878423667

`A008578(n+2)-A276847(A008578(n+2))`
-/

namespace A276807.P8258593490878423667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) - A276847 (A008578 (n + 2)).toNat

end

end A276807.P8258593490878423667

/-! ## A276807.P9934407156016501394

`A182986(n+2)-A276847(A182986(n+2))`
-/

namespace A276807.P9934407156016501394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 2) - A276847 (A182986 (n + 2)).toNat

end

end A276807.P9934407156016501394

/-! ## A276807.P11113643234481621943

`A276847(A001748(n+1))+Δ[A007504(n)]`
-/

namespace A276807.P11113643234481621943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A276807.P11113643234481621943

/-! ## A276807.P6781011042491730557

`A276847(A001748(n+1))+p?[A142150(n)]`
-/

namespace A276807.P6781011042491730557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276807.P6781011042491730557

/-! ## A276807.P17292118010749785075

`A276847(A001748(n+1))+A000040(n+1)`
-/

namespace A276807.P17292118010749785075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + A000040 (n + 1)

end

end A276807.P17292118010749785075

/-! ## A276807.P953623436163571035

`A276847(A001748(n+1))+A008578(n+2)`
-/

namespace A276807.P953623436163571035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + A008578 (n + 2)

end

end A276807.P953623436163571035

/-! ## A276807.P238038485500705269

`A276847(A001748(n+1))+A182986(n+2)`
-/

namespace A276807.P238038485500705269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + A182986 (n + 2)

end

end A276807.P238038485500705269

/-! ## A276807.P16111191456776845605

`A276847(A001748(n+1))+p?[A015919(n+1)]`
-/

namespace A276807.P16111191456776845605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276807.P16111191456776845605

/-! ## A276807.P16544910251150267089

`A276847(A001748(n+1))+p?[A163753(n+1)]`
-/

namespace A276807.P16544910251150267089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276847 (A001748 (n + 1)).toNat + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276807.P16544910251150267089

/-!
# A276809: Least prime p such that (p^2-1)/24 is divisible by prime(n) or 0 if no such prime exists.

The programs for A276809, there is no canonical definition to state claims against.
-/

/-! ## A276809.P2486145231695385577

`A093868(A074845(n+2))`
-/

namespace A276809.P2486145231695385577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093868 (A074845 (n + 2)).toNat

end

end A276809.P2486145231695385577

/-! ## A276809.P17893657309606909977

`A078331(3*p?[round(8*n/7)])+A000038(n)`
-/

namespace A276809.P17893657309606909977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078331 (3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat + A000038 n

end

end A276809.P17893657309606909977

/-! ## A276809.P8332316739911644770

`A078331(A001748(1+n))+A000038(n)`
-/

namespace A276809.P8332316739911644770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078331 (A001748 (1 + n)).toNat + A000038 n

end

end A276809.P8332316739911644770

/-! ## A276809.P13655126278424882228

`A078331(3*A000040(n+1))+A000038(n)`
-/

namespace A276809.P13655126278424882228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078331 (3 * A000040 (n + 1)).toNat + A000038 n

end

end A276809.P13655126278424882228

/-! ## A276809.P11483465979630029734

`or(A000007(n)+1, A078331(A001748(n+1)))`
-/

namespace A276809.P11483465979630029734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 n + 1) (A078331 (A001748 (n + 1)).toNat)

end

end A276809.P11483465979630029734

/-! ## A276809.P10692272282529032745

`A078331(A001748(n+1))+A073267(n²+10)`
-/

namespace A276809.P10692272282529032745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078331 (A001748 (n + 1)).toNat + A073267 (n ^ 2 + 10)

end

end A276809.P10692272282529032745

/-!
# A276810: Numbers n such that A045876(n) has distinct decimal digits.

The programs for A276810, there is no canonical definition to state claims against.
-/

/-! ## A276810.P6183037744506924603

`lt[A139337(n)², A052008(n)]`
-/

namespace A276810.P6183037744506924603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052008 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A276810.P6183037744506924603

/-! ## A276810.P6595086884474093997

`lt[A139337(n)², A056964(n)]`
-/

namespace A276810.P6595086884474093997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056964 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A276810.P6595086884474093997

/-! ## A276810.P459285649816447648

`lt[A139337(n)², 2*n-A056965(n)]`
-/

namespace A276810.P459285649816447648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A056965 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A276810.P459285649816447648

/-! ## A276810.P14692167641104537481

`lt[A139337(n)², A004093(5*n)+n]`
-/

namespace A276810.P14692167641104537481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004093 (5 * n) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A276810.P14692167641104537481

/-! ## A276810.P6780254420093865240

`lt[A139337(n)², xor(n, A256756(n))+n]`
-/

namespace A276810.P6780254420093865240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A256756 n) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A276810.P6780254420093865240

/-!
# A276812: Prime gap residues mod previous prime gap.

The programs for A276812, the canonical program `A276812.P16352625054792683580` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276812 has offset 1).

The definition of A276812 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276812.P16352625054792683580

`(A000040(n+3)-A000040(n+2))%(A000040(n+2)-A000040(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276812

/-- `(A000040(n+3)-A000040(n+2))%(A000040(n+2)-A000040(n+1))` -/
def P16352625054792683580.Spec : Prop :=
  ∀ n, P16352625054792683580.a n = A276812 (n + 1)

theorem P16352625054792683580.correct : P16352625054792683580.Spec := by
  intro n
  simp only [A276812, Nat.add_sub_cancel]

end A276812

/-! ## A276812.P2217875081262429176

`A031131(n+1)%A001223(n+1)`
-/

namespace A276812.P2217875081262429176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031131 (n + 1)) (A001223 (n + 1))

end

end A276812.P2217875081262429176

namespace A276812

/-- `A031131(n+1)%A001223(n+1)` -/
def P2217875081262429176.Spec : Prop :=
  ∀ n, P2217875081262429176.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P8828623097945952117

`A001223(2+n)%A001223(n+1)`
-/

namespace A276812.P8828623097945952117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (2 + n)) (A001223 (n + 1))

end

end A276812.P8828623097945952117

namespace A276812

/-- `A001223(2+n)%A001223(n+1)` -/
def P8828623097945952117.Spec : Prop :=
  ∀ n, P8828623097945952117.a n = A276812 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8828623097945952117.correct : P8828623097945952117.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A276812] [A276812.P8828623097945952117.a, A276812.P16352625054792683580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a]

end A276812

/-! ## A276812.P10258111500194553786

`A001223(n+2)-A001223(n+1)*A274263(n+1)`
-/

namespace A276812.P10258111500194553786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 2) - A001223 (n + 1) * A274263 (n + 1)

end

end A276812.P10258111500194553786

namespace A276812

/-- `A001223(n+2)-A001223(n+1)*A274263(n+1)` -/
def P10258111500194553786.Spec : Prop :=
  ∀ n, P10258111500194553786.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P1035946314911463874

`A075527(n+1)%A001223(n+1)`
-/

namespace A276812.P1035946314911463874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075527 (n + 1)) (A001223 (n + 1))

end

end A276812.P1035946314911463874

namespace A276812

/-- `A075527(n+1)%A001223(n+1)` -/
def P1035946314911463874.Spec : Prop :=
  ∀ n, P1035946314911463874.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P3734918114525062659

`Δ[A065091(n+1)]%log2(A218075(n+1))`
-/

namespace A276812.P3734918114525062659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (SequenceMachineLib.roundAway (Real.logb 2 (A218075 (n + 1) : ℝ)))

end

end A276812.P3734918114525062659

namespace A276812

/-- `Δ[A065091(n+1)]%log2(A218075(n+1))` -/
def P3734918114525062659.Spec : Prop :=
  ∀ n, P3734918114525062659.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P2687796477760871366

`Δ[A092949(n+1)]%log2(A218075(n+1))`
-/

namespace A276812.P2687796477760871366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (SequenceMachineLib.roundAway (Real.logb 2 (A218075 (n + 1) : ℝ)))

end

end A276812.P2687796477760871366

namespace A276812

/-- `Δ[A092949(n+1)]%log2(A218075(n+1))` -/
def P2687796477760871366.Spec : Prop :=
  ∀ n, P2687796477760871366.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P13168073561038789983

`A075526(n+2)%A075526(1+n)`
-/

namespace A276812.P13168073561038789983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075526 (n + 2)) (A075526 (1 + n))

end

end A276812.P13168073561038789983

namespace A276812

/-- `A075526(n+2)%A075526(1+n)` -/
def P13168073561038789983.Spec : Prop :=
  ∀ n, P13168073561038789983.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P15964974395617929764

`A054541(n+3)%A054541(2+n)`
-/

namespace A276812.P15964974395617929764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054541 (n + 3)) (A054541 (2 + n))

end

end A276812.P15964974395617929764

namespace A276812

/-- `A054541(n+3)%A054541(2+n)` -/
def P15964974395617929764.Spec : Prop :=
  ∀ n, P15964974395617929764.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P4115649407647340675

`A125266(n+3)%A125266(n+2)`
-/

namespace A276812.P4115649407647340675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125266 (n + 3)) (A125266 (n + 2))

end

end A276812.P4115649407647340675

namespace A276812

/-- `A125266(n+3)%A125266(n+2)` -/
def P4115649407647340675.Spec : Prop :=
  ∀ n, P4115649407647340675.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P15185628402843735477

`Δ[A000040(n+2)]%Δ[A000040(n+1)]`
-/

namespace A276812.P15185628402843735477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (f2 (n + 1) - f2 n)

end

end A276812.P15185628402843735477

namespace A276812

/-- `Δ[A000040(n+2)]%Δ[A000040(n+1)]` -/
def P15185628402843735477.Spec : Prop :=
  ∀ n, P15185628402843735477.a n = A276812 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P15185628402843735477.correct : P15185628402843735477.Spec := by
  sequence_tactic Tactics.unfold [A276812] [A276812.P15185628402843735477.f1, A276812.P15185628402843735477.f2, A276812.P15185628402843735477.a, A276812.P16352625054792683580.a] []

end A276812

/-! ## A276812.P14968062493357877255

`(A000040(n+3)-A000040(n+1))%(A141042(n+1)/(n+1))`
-/

namespace A276812.P14968062493357877255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 3) - A000040 (n + 1)) (SequenceMachineLib.roundAway ((A141042 (n + 1) : ℚ) / (n + 1 : ℚ)))

end

end A276812.P14968062493357877255

namespace A276812

/-- `(A000040(n+3)-A000040(n+1))%(A141042(n+1)/(n+1))` -/
def P14968062493357877255.Spec : Prop :=
  ∀ n, P14968062493357877255.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P11135292323184790884

`A166597(p?[2*n+1])%(A000040(n+2)-A000040(n+1))`
-/

namespace A276812.P11135292323184790884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166597 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))) (A000040 (n + 2) - A000040 (n + 1))

end

end A276812.P11135292323184790884

namespace A276812

/-- `A166597(p?[2*n+1])%(A000040(n+2)-A000040(n+1))` -/
def P11135292323184790884.Spec : Prop :=
  ∀ n, P11135292323184790884.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P2722672296112566217

`A031131(n+1)%A219606(A005408(n))`
-/

namespace A276812.P2722672296112566217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031131 (n + 1)) (A219606 (A005408 n).toNat)

end

end A276812.P2722672296112566217

namespace A276812

/-- `A031131(n+1)%A219606(A005408(n))` -/
def P2722672296112566217.Spec : Prop :=
  ∀ n, P2722672296112566217.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P13470346335385018348

`A001223(n+2)%A219606(A005408(n))`
-/

namespace A276812.P13470346335385018348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 2)) (A219606 (A005408 n).toNat)

end

end A276812.P13470346335385018348

namespace A276812

/-- `A001223(n+2)%A219606(A005408(n))` -/
def P13470346335385018348.Spec : Prop :=
  ∀ n, P13470346335385018348.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P12030218802415612383

`Δ[A001043(n+1)]%A219606(A005408(n))`
-/

namespace A276812.P12030218802415612383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A219606 (A005408 n).toNat)

end

end A276812.P12030218802415612383

namespace A276812

/-- `Δ[A001043(n+1)]%A219606(A005408(n))` -/
def P12030218802415612383.Spec : Prop :=
  ∀ n, P12030218802415612383.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P17656249088245928682

`Δ[A045344(n+1)]%A219606(A005408(n))`
-/

namespace A276812.P17656249088245928682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A219606 (A005408 n).toNat)

end

end A276812.P17656249088245928682

namespace A276812

/-- `Δ[A045344(n+1)]%A219606(A005408(n))` -/
def P17656249088245928682.Spec : Prop :=
  ∀ n, P17656249088245928682.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P10257286540466472612

`Δ[A065091(n+1)]%A219606(A005408(n))`
-/

namespace A276812.P10257286540466472612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A219606 (A005408 n).toNat)

end

end A276812.P10257286540466472612

namespace A276812

/-- `Δ[A065091(n+1)]%A219606(A005408(n))` -/
def P10257286540466472612.Spec : Prop :=
  ∀ n, P10257286540466472612.a n = A276812 (n + 1)

end A276812

/-! ## A276812.P16385390552347612401

`Δ[A000040(n+2)]%A219606(A005408(n))`
-/

namespace A276812.P16385390552347612401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A219606 (A005408 n).toNat)

end

end A276812.P16385390552347612401

namespace A276812

/-- `Δ[A000040(n+2)]%A219606(A005408(n))` -/
def P16385390552347612401.Spec : Prop :=
  ∀ n, P16385390552347612401.a n = A276812 (n + 1)

end A276812

/-!
# A276818: Composite numbers n such that b^gpf(n) == b (mod n) for every integer b, where gpf(n) = A006530(n).

The programs for A276818, there is no canonical definition to state claims against.
-/

/-! ## A276818.P6533318022385154635

`∩[A298540(n+1), A340058(n+1)]`
-/

namespace A276818.P6533318022385154635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276818.P6533318022385154635

/-! ## A276818.P2327686178478492214

`∩[A326535(n+1), A340058(n+1)]`
-/

namespace A276818.P2327686178478492214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276818.P2327686178478492214

/-! ## A276818.P9556326110570986415

`A120944(A351467(n+1)%A333445(2*(n+2)))`
-/

namespace A276818.P9556326110570986415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (Int.tmod (A351467 (n + 1)) (A333445 (2 * (n + 2)))).toNat

end

end A276818.P9556326110570986415

/-! ## A276818.P13096049772006816074

`filter[A168389(2*(n+1)), A354819(#)]`
-/

namespace A276818.P13096049772006816074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168389 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A276818.P13096049772006816074

/-!
# A276819: a(n) = (9*n^2 - n)/2 + 1.

The programs for A276819, the canonical program `A276819.P10114342423501417068` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276819 has offset 0).

The definition of A276819 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9*n²-n)/2+1` (program `A276819.P6768116376441466176`, by `A276819.P6768116376441466176.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A276819.P8369979209507976273

`ogf((1+2x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A276819.P8369979209507976273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 6] [1, -3, 3, -1] n

end

end A276819.P8369979209507976273

namespace A276819

/-- `ogf((1+2x+6x^2)/(1-3x+3x^2-x^3))` -/
def P8369979209507976273.Spec : Prop :=
  ∀ n, P8369979209507976273.a n = A276819 n

/-- Found by the tactic `generating_function`. -/
theorem P8369979209507976273.correct : P8369979209507976273.Spec := by
  sequence_tactic Tactics.generating_function [A276819] [A276819.P8369979209507976273.a, A276819.P10114342423501417068.a] [] {numerator := [1, 2, 6], denominator := [1, -3, 3, -1], expansion := "program", seeds := 1, shifts := [1], features := []}

end A276819

/-! ## A276819.P6768116376441466176

`(9*n²-n)/2+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A276819.P6768116376441466176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 2 + 1

end

end A276819.P6768116376441466176

namespace A276819

/-- `(9*n²-n)/2+1` -/
def P6768116376441466176.Spec : Prop :=
  ∀ n, P6768116376441466176.a n = (A276819 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P6768116376441466176.correct : P6768116376441466176.Spec := by
  sequence_tactic Tactics.induction_first_order [A276819] [A276819.P6768116376441466176.a, A276819.P10114342423501417068.a] []

end A276819

/-! ## A276819.P7364522915630250385

`a(n-1)+9*n-5` with `a(0)=1`
-/

namespace A276819.P7364522915630250385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (9 * n : ℤ) - 5

end

end A276819.P7364522915630250385

namespace A276819

/-- `a(n-1)+9*n-5` -/
def P7364522915630250385.Spec : Prop :=
  ∀ n, P7364522915630250385.a n = A276819 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7364522915630250385.correct : P7364522915630250385.Spec := by
  sequence_tactic Tactics.unfold_ring [A276819] [A276819.P7364522915630250385.a, A276819.P10114342423501417068.a] []

end A276819

/-! ## A276819.P5757195969340917864

`C(9*n, 2)/9+1`
-/

namespace A276819.P5757195969340917864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (9 * n) 2 : ℚ) / 9 + 1

end

end A276819.P5757195969340917864

namespace A276819

/-- `C(9*n, 2)/9+1` -/
def P5757195969340917864.Spec : Prop :=
  ∀ n, P5757195969340917864.a n = (A276819 n : ℚ)

end A276819

/-! ## A276819.P2510744754525214286

`∑[9+a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A276819.P2510744754525214286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  9 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276819.P2510744754525214286

namespace A276819

/-- `∑[9+a(n-1)]` -/
def P2510744754525214286.Spec : Prop :=
  ∀ n, (P2510744754525214286.a n : ℤ) = A276819 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2510744754525214286.correct : P2510744754525214286.Spec := by
  sequence_tactic Tactics.keepers_merged [A276819] [A276819.P2510744754525214286.f1, A276819.P2510744754525214286.a, A276819.P10114342423501417068.a] []

end A276819

/-! ## A276819.P7690827080476056417

`1+C(3*n, 2)+n`
-/

namespace A276819.P7690827080476056417
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (Nat.choose (3 * n) 2 + n)

end

end A276819.P7690827080476056417

namespace A276819

/-- `1+C(3*n, 2)+n` -/
def P7690827080476056417.Spec : Prop :=
  ∀ n, (P7690827080476056417.a n : ℤ) = A276819 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7690827080476056417.correct : P7690827080476056417.Spec := by
  sequence_tactic Tactics.offset_window_closers [A276819] [A276819.P7690827080476056417.a, A276819.P10114342423501417068.a] []

end A276819

/-! ## A276819.P5183656271793820085

`∑[ogf((1+2x+6x^2)/(1-2x+x^2))]`
-/

namespace A276819.P5183656271793820085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 6] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276819.P5183656271793820085

namespace A276819

/-- `∑[ogf((1+2x+6x^2)/(1-2x+x^2))]` -/
def P5183656271793820085.Spec : Prop :=
  ∀ n, P5183656271793820085.a n = A276819 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5183656271793820085.correct : P5183656271793820085.Spec := by
  sequence_tactic Tactics.keepers_merged [A276819] [A276819.P5183656271793820085.f1, A276819.P5183656271793820085.a, A276819.P10114342423501417068.a] []

end A276819

/-! ## A276819.P17742881569200498190

`6-∑[a(n-1)-9]` with `a(0)=5`
-/

namespace A276819.P17742881569200498190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276819.P17742881569200498190

namespace A276819

/-- `6-∑[a(n-1)-9]` -/
def P17742881569200498190.Spec : Prop :=
  ∀ n, P17742881569200498190.a n = A276819 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17742881569200498190.correct : P17742881569200498190.Spec := by
  sequence_tactic Tactics.keepers_merged [A276819] [A276819.P17742881569200498190.f1, A276819.P17742881569200498190.a, A276819.P10114342423501417068.a] []

end A276819

/-! ## A276819.P2837868513548290052

`∑[lcm(3, 2*n+n-1)-2]`
-/

namespace A276819.P2837868513548290052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 ((2 * n : ℤ) + ((n : ℤ) - 1)) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276819.P2837868513548290052

namespace A276819

/-- `∑[lcm(3, 2*n+n-1)-2]` -/
def P2837868513548290052.Spec : Prop :=
  ∀ n, P2837868513548290052.a n = A276819 n

end A276819

/-! ## A276819.P10114342423501417068

`floor(a(n-1)-(5-9*n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276819

/-- `floor(a(n-1)-(5-9*n))` -/
def P10114342423501417068.Spec : Prop :=
  ∀ n, P10114342423501417068.a n = A276819 n

theorem P10114342423501417068.correct : P10114342423501417068.Spec := by
  intro n
  simp only [A276819]

end A276819

/-! ## A276819.P11152167479853715593

`abs(n-A006137(n))`
-/

namespace A276819.P11152167479853715593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A006137 n|

end

end A276819.P11152167479853715593

namespace A276819

/-- `abs(n-A006137(n))` -/
def P11152167479853715593.Spec : Prop :=
  ∀ n, P11152167479853715593.a n = A276819 n

end A276819

/-! ## A276819.P11377841473311193485

`ceil((A010002(n)-n)/2)`
-/

namespace A276819.P11377841473311193485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A010002 n - (n : ℤ) : ℚ) / 2⌉

end

end A276819.P11377841473311193485

namespace A276819

/-- `ceil((A010002(n)-n)/2)` -/
def P11377841473311193485.Spec : Prop :=
  ∀ n, P11377841473311193485.a n = A276819 n

end A276819

/-! ## A276819.P10575128708086587062

`round((A247792(n)-n)/2)`
-/

namespace A276819.P10575128708086587062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A247792 n - (n : ℤ) : ℚ) / 2)

end

end A276819.P10575128708086587062

namespace A276819

/-- `round((A247792(n)-n)/2)` -/
def P10575128708086587062.Spec : Prop :=
  ∀ n, P10575128708086587062.a n = A276819 n

end A276819

/-! ## A276819.P2396619102522524231

`∑[A179805(n+1)-2]`
-/

namespace A276819.P2396619102522524231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179805 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276819.P2396619102522524231

namespace A276819

/-- `∑[A179805(n+1)-2]` -/
def P2396619102522524231.Spec : Prop :=
  ∀ n, P2396619102522524231.a n = A276819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2396619102522524231.correct : P2396619102522524231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276819] [A276819.P2396619102522524231.f1, A276819.P2396619102522524231.a, A276819.P10114342423501417068.a] [A179805, A179805.P4436965292731325163.a]

end A276819

/-! ## A276819.P10482547017902756431

`(Δ[A226450(n)]+1)/2`
-/

namespace A276819.P10482547017902756431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226450 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1 : ℚ) / 2

end

end A276819.P10482547017902756431

namespace A276819

/-- `(Δ[A226450(n)]+1)/2` -/
def P10482547017902756431.Spec : Prop :=
  ∀ n, P10482547017902756431.a n = (A276819 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10482547017902756431.correct : P10482547017902756431.Spec := by
  sequence_tactic Tactics.recursion_induction_references [A276819] [A276819.P10482547017902756431.f1, A276819.P10482547017902756431.a, A276819.P10114342423501417068.a] [A226450, A226450.P15708609786639552732.a] {seeds := 1, shifts := [1], recursive := "canonical", features := []}

end A276819

/-! ## A276819.P5849539957354802643

`Δ[A002411(n)+(n-2)*(n²-n)]`
-/

namespace A276819.P5849539957354802643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 n + ((n : ℤ) - 2) * ((n ^ 2 : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276819.P5849539957354802643

namespace A276819

/-- `Δ[A002411(n)+(n-2)*(n²-n)]` -/
def P5849539957354802643.Spec : Prop :=
  ∀ n, P5849539957354802643.a n = A276819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5849539957354802643.correct : P5849539957354802643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276819] [A276819.P5849539957354802643.f1, A276819.P5849539957354802643.a, A276819.P10114342423501417068.a] [A002411, A002411.P3000284336972342338.a]

end A276819

/-! ## A276819.P10746567568880990885

`Δ[A007531(n)+A002411(n)]`
-/

namespace A276819.P10746567568880990885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 n + A002411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276819.P10746567568880990885

namespace A276819

/-- `Δ[A007531(n)+A002411(n)]` -/
def P10746567568880990885.Spec : Prop :=
  ∀ n, P10746567568880990885.a n = A276819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10746567568880990885.correct : P10746567568880990885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276819] [A276819.P10746567568880990885.f1, A276819.P10746567568880990885.a, A276819.P10114342423501417068.a] [A002411, A002411.P3000284336972342338.a, A007531, A007531.P15538264737483534371.a]

end A276819

/-! ## A276819.P4122436594170974095

`∑[A135042(2*n)-n]`
-/

namespace A276819.P4122436594170974095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135042 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276819.P4122436594170974095

namespace A276819

/-- `∑[A135042(2*n)-n]` -/
def P4122436594170974095.Spec : Prop :=
  ∀ n, P4122436594170974095.a n = A276819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4122436594170974095.correct : P4122436594170974095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276819] [A276819.P4122436594170974095.f1, A276819.P4122436594170974095.a, A276819.P10114342423501417068.a] [A135042, A135042.P16184433934380420512.a]

end A276819

/-! ## A276819.P5843392112665039828

`record[A000217(A168237(n))-(n-1)]`
-/

namespace A276819.P5843392112665039828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A168237 n).toNat - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276819.P5843392112665039828

namespace A276819

/-- `record[A000217(A168237(n))-(n-1)]` -/
def P5843392112665039828.Spec : Prop :=
  ∀ n, P5843392112665039828.a n = A276819 n

end A276819

/-!
# A276822: Complement of A063662.

The programs for A276822, there is no canonical definition to state claims against.
-/

/-! ## A276822.P9059550374500944427

`comp[A063662(n)]`
-/

namespace A276822.P9059550374500944427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063662 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276822.P9059550374500944427

/-! ## A276822.P4807267558885310252

`lt[sqrt(A100771(n)), A225693(n)]`
-/

namespace A276822.P4807267558885310252
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A100771 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A276822.P4807267558885310252

/-! ## A276822.P8731988814553969381

`lt[log2(A117462(n+1)), A225693(n)]`
-/

namespace A276822.P8731988814553969381
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A117462 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A276822.P8731988814553969381

/-! ## A276822.P10843282878537009415

`lt[atan(A118511(n+1)), A225693(n)]`
-/

namespace A276822.P10843282878537009415
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A118511 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A276822.P10843282878537009415

/-! ## A276822.P1469050516527263479

`lt[atan(A173883(n+2)), A225693(n)]`
-/

namespace A276822.P1469050516527263479
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A173883 (n + 2) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A276822.P1469050516527263479

/-!
# A276824: a(n) = p-s, where s = Sum_{i=1..n} prime(i) and p = primepi(prime(n)^2).

The programs for A276824, the canonical program `A276824.P1865868106888623118` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276824 has offset 1).

The definition of A276824 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276824.P1865868106888623118

`A000879(n+1)-A007504(n+1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A276824

/-- `A000879(n+1)-A007504(n+1)` -/
def P1865868106888623118.Spec : Prop :=
  ∀ n, P1865868106888623118.a n = A276824 (n + 1)

theorem P1865868106888623118.correct : P1865868106888623118.Spec := by
  intro n
  simp only [A276824, Nat.add_sub_cancel]

end A276824

/-! ## A276824.P1410394499260368134

`∑[A050216(n)-Δ[A007504(n)]]`
-/

namespace A276824.P1410394499260368134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P1410394499260368134

namespace A276824

/-- `∑[A050216(n)-Δ[A007504(n)]]` -/
def P1410394499260368134.Spec : Prop :=
  ∀ n, P1410394499260368134.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P15770183815388342280

`∑[A050216(n)-A000040(n+1)]`
-/

namespace A276824.P15770183815388342280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n - A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P15770183815388342280

namespace A276824

/-- `∑[A050216(n)-A000040(n+1)]` -/
def P15770183815388342280.Spec : Prop :=
  ∀ n, P15770183815388342280.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P13134896403653756801

`∑[A050216(n)]-A007504(n+1)`
-/

namespace A276824.P13134896403653756801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A007504 (n + 1)

end

end A276824.P13134896403653756801

namespace A276824

/-- `∑[A050216(n)]-A007504(n+1)` -/
def P13134896403653756801.Spec : Prop :=
  ∀ n, P13134896403653756801.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P10734780373701341395

`∑[A050216(n)-record[A006530(n+2)]]`
-/

namespace A276824.P10734780373701341395
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P10734780373701341395

namespace A276824

/-- `∑[A050216(n)-record[A006530(n+2)]]` -/
def P10734780373701341395.Spec : Prop :=
  ∀ n, P10734780373701341395.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P687795990783258049

`∑[A050216(n)-record[A020639(n+2)]]`
-/

namespace A276824.P687795990783258049
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P687795990783258049

namespace A276824

/-- `∑[A050216(n)-record[A020639(n+2)]]` -/
def P687795990783258049.Spec : Prop :=
  ∀ n, P687795990783258049.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P2035276415188520853

`A000879(n+1)-∑[A000040(n+1)]`
-/

namespace A276824.P2035276415188520853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000879 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P2035276415188520853

namespace A276824

/-- `A000879(n+1)-∑[A000040(n+1)]` -/
def P2035276415188520853.Spec : Prop :=
  ∀ n, P2035276415188520853.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P16245061532684003805

`A000879(n+1)-∑[record[A006530(n+2)]]`
-/

namespace A276824.P16245061532684003805
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000879 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P16245061532684003805

namespace A276824

/-- `A000879(n+1)-∑[record[A006530(n+2)]]` -/
def P16245061532684003805.Spec : Prop :=
  ∀ n, P16245061532684003805.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P3430220196605573420

`A000879(n+1)-∑[record[A020639(n+2)]]`
-/

namespace A276824.P3430220196605573420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000879 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P3430220196605573420

namespace A276824

/-- `A000879(n+1)-∑[record[A020639(n+2)]]` -/
def P3430220196605573420.Spec : Prop :=
  ∀ n, P3430220196605573420.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P14903469772951016391

`A062773(n+1)-1-∑[record[A020639(n+2)]]`
-/

namespace A276824.P14903469772951016391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062773 (n + 1) - 1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276824.P14903469772951016391

namespace A276824

/-- `A062773(n+1)-1-∑[record[A020639(n+2)]]` -/
def P14903469772951016391.Spec : Prop :=
  ∀ n, P14903469772951016391.a n = A276824 (n + 1)

end A276824

/-! ## A276824.P13888465290659419549

`A181962(n+1)-A060939(n+1)`
-/

namespace A276824.P13888465290659419549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181962 (n + 1) - A060939 (n + 1)

end

end A276824.P13888465290659419549

namespace A276824

/-- `A181962(n+1)-A060939(n+1)` -/
def P13888465290659419549.Spec : Prop :=
  ∀ n, P13888465290659419549.a n = A276824 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13888465290659419549.correct : P13888465290659419549.Spec := by
  sequence_tactic Tactics.unfold_references [A276824] [A276824.P13888465290659419549.a, A276824.P1865868106888623118.a] [A000879, A000879.P11642258310759995278.a, A007504, A007504.P14310834286015847203.a, A060939, A060939.P1241768612471461444.a, A181962, A181962.P15147201020200271264.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001248, A001248.P16278241061688229202.a, A014284, A014284.P18183547548072881472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a] {features := ["choose"]}

end A276824

/-! ## A276824.P7670029422945316749

`A079047(n+1)-A101301(n+1)`
-/

namespace A276824.P7670029422945316749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079047 (n + 1) - A101301 (n + 1)

end

end A276824.P7670029422945316749

namespace A276824

/-- `A079047(n+1)-A101301(n+1)` -/
def P7670029422945316749.Spec : Prop :=
  ∀ n, P7670029422945316749.a n = A276824 (n + 1)

end A276824

/-!
# A276825: Number of ways to write n as x^3 + P_2, where x and P_2 are positive integers with P_2 a product of at most two primes.

The programs for A276825, there is no canonical definition to state claims against.
-/

/-! ## A276825.P14598637609691713344

`gcd(A048766(n), A242390(A049450(n)))`
-/

namespace A276825.P14598637609691713344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A048766 n) (A242390 (A049450 n).toNat)

end

end A276825.P14598637609691713344

/-! ## A276825.P18412726643468428581

`gcd(A069160(n+1), A297045(A201598(n+1)))`
-/

namespace A276825.P18412726643468428581
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A069160 (n + 1)) (A297045 (A201598 (n + 1)).toNat)

end

end A276825.P18412726643468428581

/-!
# A276827: Primes p such that the greatest prime factor of 3*p+1 is at most 5.

The programs for A276827, there is no canonical definition to state claims against.
-/

/-! ## A276827.P12707321974471898926

`p?[floor(A054901(n+1)/3)]`
-/

namespace A276827.P12707321974471898926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A054901 (n + 1) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276827.P12707321974471898926

/-! ## A276827.P2517250641403492346

`p?[floor(A054774(n+1)/6)]`
-/

namespace A276827.P2517250641403492346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A054774 (n + 1) : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276827.P2517250641403492346

/-! ## A276827.P5862939721285063807

`p?[A026142(A003592(n+1))]`
-/

namespace A276827.P5862939721285063807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026142 (A003592 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276827.P5862939721285063807

/-! ## A276827.P9126813335915836968

`p?[A004396(A054774(n+1))]`
-/

namespace A276827.P9126813335915836968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A054774 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276827.P9126813335915836968

/-! ## A276827.P13250551890074529219

`p?[A092092(A306074(n+1))]`
-/

namespace A276827.P13250551890074529219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092092 (A306074 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276827.P13250551890074529219

/-!
# A276830: Number of ways to write n as ((p-1)/2)^2 + P_2, where p is an odd prime and P_2 is a product of at most two primes.

The programs for A276830, there is no canonical definition to state claims against.
-/

/-! ## A276830.P4986289402013252811

`A001221(or(A057508(n), A147655(n)))`
-/

namespace A276830.P4986289402013252811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.lor (A057508 n) (A147655 n)).toNat

end

end A276830.P4986289402013252811

/-! ## A276830.P3056131034309066362

`A060500(A050680(n+1)*A105612(n+1))`
-/

namespace A276830.P3056131034309066362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A050680 (n + 1) * A105612 (n + 1)).toNat

end

end A276830.P3056131034309066362

/-! ## A276830.P10955499413895252317

`A245192(A003603(2*(n+1))*A332277(n))`
-/

namespace A276830.P10955499413895252317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245192 (A003603 (2 * (n + 1)) * A332277 n).toNat

end

end A276830.P10955499413895252317

/-!
# A276833: Sum of mu(d)*phi(d) over divisors d of n.

The programs for A276833, the canonical program `A276833.P16656895024889721168` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276833 has offset 1).

The definition of A276833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276833.P16656895024889721168

`∑{d}[n+1, A008683(#)*A000010(#)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A276833

/-- `∑{d}[n+1, A008683(#)*A000010(#)]` -/
def P16656895024889721168.Spec : Prop :=
  ∀ n, P16656895024889721168.a n = A276833 (n + 1)

theorem P16656895024889721168.correct : P16656895024889721168.Spec := by
  intro n
  simp only [A276833, Nat.add_sub_cancel]

end A276833

/-! ## A276833.P1567241581048185234

`∑{#}[n, A008683(lcm(#+1, n+1)/(#+1))]`
-/

namespace A276833.P1567241581048185234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008683 (SequenceMachineLib.roundAway ((Nat.lcm (k + 1) (n + 1) : ℚ) / (k + 1 : ℚ))).toNat

end

end A276833.P1567241581048185234

namespace A276833

/-- `∑{#}[n, A008683(lcm(#+1, n+1)/(#+1))]` -/
def P1567241581048185234.Spec : Prop :=
  ∀ n, P1567241581048185234.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P3941116722379753236

`∏{p}[1+n, 2-#]`
-/

namespace A276833.P3941116722379753236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (2 - (p : ℤ))

end

end A276833.P3941116722379753236

namespace A276833

/-- `∏{p}[1+n, 2-#]` -/
def P3941116722379753236.Spec : Prop :=
  ∀ n, P3941116722379753236.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P2772961632796319238

`∑{d}[n+1, A097945(#)]`
-/

namespace A276833.P2772961632796319238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A097945 d

end

end A276833.P2772961632796319238

namespace A276833

/-- `∑{d}[n+1, A097945(#)]` -/
def P2772961632796319238.Spec : Prop :=
  ∀ n, P2772961632796319238.a n = A276833 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2772961632796319238.correct : P2772961632796319238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276833] [A276833.P2772961632796319238.f1, A276833.P2772961632796319238.a, A276833.P16656895024889721168.f1, A276833.P16656895024889721168.a] [A000010, A000010.P4673923239450215316.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A097945, A097945.P17891307065150780827.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A276833

/-! ## A276833.P8344361784108470686

`A130054(∏{p}[n+1, #])`
-/

namespace A276833.P8344361784108470686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130054 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A276833.P8344361784108470686

namespace A276833

/-- `A130054(∏{p}[n+1, #])` -/
def P8344361784108470686.Spec : Prop :=
  ∀ n, P8344361784108470686.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P10595698149078098893

`∑{d}[A007947(n+1), A023900(#)]`
-/

namespace A276833.P10595698149078098893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A023900 d

end

end A276833.P10595698149078098893

namespace A276833

/-- `∑{d}[A007947(n+1), A023900(#)]` -/
def P10595698149078098893.Spec : Prop :=
  ∀ n, P10595698149078098893.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P12046956836474571921

`∑{d}[A007947(n+1), A323407(#)]`
-/

namespace A276833.P12046956836474571921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A323407 d

end

end A276833.P12046956836474571921

namespace A276833

/-- `∑{d}[A007947(n+1), A323407(#)]` -/
def P12046956836474571921.Spec : Prop :=
  ∀ n, P12046956836474571921.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P3525768026283866128

`A003966(n+1)/A349340(n+1)`
-/

namespace A276833.P3525768026283866128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003966 (n + 1) : ℚ) / (A349340 (n + 1) : ℚ)

end

end A276833.P3525768026283866128

namespace A276833

/-- `A003966(n+1)/A349340(n+1)` -/
def P3525768026283866128.Spec : Prop :=
  ∀ n, P3525768026283866128.a n = (A276833 (n + 1) : ℚ)

end A276833

/-! ## A276833.P17578924414617286898

`∑{d}[n+1, A003557(#)*A023900((n+1)/#)]`
-/

namespace A276833.P17578924414617286898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A003557 d * A023900 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A276833.P17578924414617286898

namespace A276833

/-- `∑{d}[n+1, A003557(#)*A023900((n+1)/#)]` -/
def P17578924414617286898.Spec : Prop :=
  ∀ n, P17578924414617286898.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P15774755778038677714

`∑{d}[n+1, A000005(#)*A341635((n+1)/#)]`
-/

namespace A276833.P15774755778038677714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A341635 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A276833.P15774755778038677714

namespace A276833

/-- `∑{d}[n+1, A000005(#)*A341635((n+1)/#)]` -/
def P15774755778038677714.Spec : Prop :=
  ∀ n, P15774755778038677714.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P13276450033634291740

`∑{d}[n+1, A055615(#)*A326306((n+1)/#)]`
-/

namespace A276833.P13276450033634291740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A326306 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A276833.P13276450033634291740

namespace A276833

/-- `∑{d}[n+1, A055615(#)*A326306((n+1)/#)]` -/
def P13276450033634291740.Spec : Prop :=
  ∀ n, P13276450033634291740.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P13652440544021545153

`∑{d}[n+1, A062953(#)*A349356((n+1)/#)]`
-/

namespace A276833.P13652440544021545153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062953 d * A349356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A276833.P13652440544021545153

namespace A276833

/-- `∑{d}[n+1, A062953(#)*A349356((n+1)/#)]` -/
def P13652440544021545153.Spec : Prop :=
  ∀ n, P13652440544021545153.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P8438330920816079518

`∑{d}[n+1, A130054(#)*A300717((n+1)/#)]`
-/

namespace A276833.P8438330920816079518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130054 d * A300717 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A276833.P8438330920816079518

namespace A276833

/-- `∑{d}[n+1, A130054(#)*A300717((n+1)/#)]` -/
def P8438330920816079518.Spec : Prop :=
  ∀ n, P8438330920816079518.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P9496088000718926062

`A058026(A007947(n+1))*A076479(n+1)`
-/

namespace A276833.P9496088000718926062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058026 (A007947 (n + 1)).toNat * A076479 (n + 1)

end

end A276833.P9496088000718926062

namespace A276833

/-- `A058026(A007947(n+1))*A076479(n+1)` -/
def P9496088000718926062.Spec : Prop :=
  ∀ n, P9496088000718926062.a n = A276833 (n + 1)

end A276833

/-! ## A276833.P11000120784417191621

`∑{#}[n, A008683((n+1)/gcd(n+1, #))]`
-/

namespace A276833.P11000120784417191621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) k : ℚ))).toNat

end

end A276833.P11000120784417191621

namespace A276833

/-- `∑{#}[n, A008683((n+1)/gcd(n+1, #))]` -/
def P11000120784417191621.Spec : Prop :=
  ∀ n, P11000120784417191621.a n = A276833 (n + 1)

end A276833

/-!
# A276835: Numerator of a modified exponentiated von Mangoldt function defined recursively.

The programs for A276835, there is no canonical definition to state claims against.
-/

/-! ## A276835.P9244486425800158008

`gcd(A002034(n+1), A053447(A005179(n+1)))`
-/

namespace A276835.P9244486425800158008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002034 (n + 1)) (A053447 (A005179 (n + 1)).toNat)

end

end A276835.P9244486425800158008

/-! ## A276835.P5048260723366605972

`A014963((n+1)*val(n+1, 2)!!)`
-/

namespace A276835.P5048260723366605972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 ((n + 1) * Nat.factorial (Nat.factorial (SequenceMachineLib.valuation (n + 1) 2)))

end

end A276835.P5048260723366605972

/-! ## A276835.P8892218562914266848

`gcd(∏{p}[n+1, #-1]+1, A066745(n+1))`
-/

namespace A276835.P8892218562914266848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1) + 1) (A066745 (n + 1))

end

end A276835.P8892218562914266848

/-! ## A276835.P940517650897683202

`∏{p}[n+1, #]^A243775(∏{e}[n+1, #+1])`
-/

namespace A276835.P940517650897683202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) ^ (A243775 (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) + 10) : ℤ)

end

end A276835.P940517650897683202

/-! ## A276835.P17214597481547904353

`A253141(A287199(n))`
-/

namespace A276835.P17214597481547904353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253141 (A287199 n).toNat

end

end A276835.P17214597481547904353

/-!
# A276836: Denominator of modified von Mangoldt function defined recursively.

The programs for A276836, there is no canonical definition to state claims against.
-/

/-! ## A276836.P3727465776990111366

`∏{e}[ceil(2^(n-1)*Δ[n²]), A079880(#)]`
-/

namespace A276836.P3727465776990111366
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A079880 (Nat.factorization (f1 n).natAbs p)

end

end A276836.P3727465776990111366

/-! ## A276836.P7064536276083136770

`∏{e}[A052951(n), A280497(#)]`
-/

namespace A276836.P7064536276083136770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A280497 (Nat.factorization (f1 n).natAbs p)

end

end A276836.P7064536276083136770

/-! ## A276836.P13201129475770193757

`A032742(A077168(abs(2-n)))`
-/

namespace A276836.P13201129475770193757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A077168 |2 - (n : ℤ)|.toNat).toNat

end

end A276836.P13201129475770193757

/-! ## A276836.P15128332659656469563

`∏{e}[A128135(n+1), A032742(#)]`
-/

namespace A276836.P15128332659656469563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A032742 (Nat.factorization (f1 n).natAbs p)

end

end A276836.P15128332659656469563

/-!
# A276837: Number A(n,k) of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most k elements; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A276837, there is no canonical definition to state claims against.
-/

/-! ## A276837.P12593092192679245961

`A162351(A293960(n))`
-/

namespace A276837.P12593092192679245961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162351 (A293960 n).toNat

end

end A276837.P12593092192679245961

/-! ## A276837.P1577284307774608110

`A139789(A293960(n)+2)`
-/

namespace A276837.P1577284307774608110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139789 (A293960 n + 2).toNat

end

end A276837.P1577284307774608110

/-! ## A276837.P6967827716883368695

`A285189(2*A293960(n)-A143841(n))`
-/

namespace A276837.P6967827716883368695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285189 (2 * A293960 n - A143841 n).toNat

end

end A276837.P6967827716883368695

/-! ## A276837.P3687599243633905731

`A277817(A276719(n)^(A277815(n)+1))`
-/

namespace A276837.P3687599243633905731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277817 (SequenceMachineLib.roundAway ((A276719 n : ℚ) ^ (A277815 n + 1 : ℤ))).toNat

end

end A276837.P3687599243633905731

/-!
# A276838: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most four elements.

The programs for A276838, the canonical program `A276838.P4777090333440871869` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276838 has offset 0).

The definition of A276838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276838.P4777090333440871869

`ogf((1-x^2)/(1-x-2x^2-2x^3-12x^4-8x^5+2x^6+5x^7+x^8))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276838

/-- `ogf((1-x^2)/(1-x-2x^2-2x^3-12x^4-8x^5+2x^6+5x^7+x^8))` -/
def P4777090333440871869.Spec : Prop :=
  ∀ n, P4777090333440871869.a n = A276838 n

theorem P4777090333440871869.correct : P4777090333440871869.Spec := by
  intro n
  simp only [A276838]

end A276838

/-! ## A276838.P13728959408285989521

`A276837(A052905(n+2))`
-/

namespace A276838.P13728959408285989521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (A052905 (n + 2)).toNat

end

end A276838.P13728959408285989521

namespace A276838

/-- `A276837(A052905(n+2))` -/
def P13728959408285989521.Spec : Prop :=
  ∀ n, P13728959408285989521.a n = A276838 n

end A276838

/-! ## A276838.P5581986784671935514

`A122957(A042467(n))`
-/

namespace A276838.P5581986784671935514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122957 (A042467 n).toNat

end

end A276838.P5581986784671935514

namespace A276838

/-- `A122957(A042467(n))` -/
def P5581986784671935514.Spec : Prop :=
  ∀ n, P5581986784671935514.a n = A276838 n

end A276838

/-!
# A276839: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most five elements.

The programs for A276839, the canonical program `A276839.P16555233269578921024` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276839 has offset 0).

The definition of A276839 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276839.P16555233269578921024

`ogf((1-x^2-3x^3-5x^5-x^6-x^8)/(1-x-2x^2-5x^3-9x^4-70x^5-75x^6-61x^7+24x^8+95x^9+97x^10+138x^11+53x^12-3x^13+6x^14+7x^15+x^16))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276839

/-- `ogf((1-x^2-3x^3-5x^5-x^6-x^8)/(1-x-2x^2-5x^3-9x^4-70x^5-75x^6-61x^7+24x^8+95x^9+97x^10+138x^11+53x^12-3x^13+6x^14+7x^15+x^16))` -/
def P16555233269578921024.Spec : Prop :=
  ∀ n, P16555233269578921024.a n = A276839 n

theorem P16555233269578921024.correct : P16555233269578921024.Spec := by
  intro n
  simp only [A276839]

end A276839

/-! ## A276839.P18271172768754506066

`A276837(A055999(n+3))`
-/

namespace A276839.P18271172768754506066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (A055999 (n + 3)).toNat

end

end A276839.P18271172768754506066

namespace A276839

/-- `A276837(A055999(n+3))` -/
def P18271172768754506066.Spec : Prop :=
  ∀ n, P18271172768754506066.a n = A276839 n

end A276839

/-! ## A276839.P3746298475902951377

`A086571(A276840(n+1))`
-/

namespace A276839.P3746298475902951377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086571 (A276840 (n + 1)).toNat

end

end A276839.P3746298475902951377

namespace A276839

/-- `A086571(A276840(n+1))` -/
def P3746298475902951377.Spec : Prop :=
  ∀ n, P3746298475902951377.a n = A276839 n

end A276839

/-!
# A276840: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most six elements.

The programs for A276840, there is no canonical definition to state claims against.
-/

/-! ## A276840.P1921471122598592951

`A276837(C(n+7, 2)+n)`
-/

namespace A276840.P1921471122598592951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (Nat.choose (n + 7) 2 + n)

end

end A276840.P1921471122598592951

/-! ## A276840.P12978389634834661923

`filter[A187741(n+1), A286922(#)]`
-/

namespace A276840.P12978389634834661923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187741 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A286922 (f1 j).toNat = 1) n)

end

end A276840.P12978389634834661923

/-! ## A276840.P1038567509871367263

`A178011(A178011(A273730(n+1))+n)`
-/

namespace A276840.P1038567509871367263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178011 (A178011 (A273730 (n + 1)).toNat + (n : ℤ)).toNat

end

end A276840.P1038567509871367263

/-! ## A276840.P3841116360206014128

`A000142(n)/A000142(A184965(n+1))`
-/

namespace A276840.P3841116360206014128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A000142 (A184965 (n + 1)).toNat : ℚ)

end

end A276840.P3841116360206014128

/-!
# A276841: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most seven elements.

The programs for A276841, there is no canonical definition to state claims against.
-/

/-! ## A276841.P4661651905395799566

`A276837(A155212(n+4))`
-/

namespace A276841.P4661651905395799566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (A155212 (n + 4)).toNat

end

end A276841.P4661651905395799566

/-! ## A276841.P6144362616149928139

`A347188(A014260(n+1))`
-/

namespace A276841.P6144362616149928139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347188 (A014260 (n + 1)).toNat

end

end A276841.P6144362616149928139

/-! ## A276841.P7530163158209844041

`A000142(n)/A000142(A184965(n))`
-/

namespace A276841.P7530163158209844041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A000142 (A184965 n).toNat : ℚ)

end

end A276841.P7530163158209844041

/-!
# A276842: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most eight elements.

The programs for A276842, there is no canonical definition to state claims against.
-/

/-! ## A276842.P6028354675705271403

`A276837(C(n+9, 2)+n)`
-/

namespace A276842.P6028354675705271403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (Nat.choose (n + 9) 2 + n)

end

end A276842.P6028354675705271403

/-! ## A276842.P10124523195120736344

`A260325(A109443(n+1))`
-/

namespace A276842.P10124523195120736344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260325 (A109443 (n + 1)).toNat

end

end A276842.P10124523195120736344

/-!
# A276843: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most nine elements.

The programs for A276843, there is no canonical definition to state claims against.
-/

/-! ## A276843.P8872365414778207902

`A276837(eq[9, A025581(n)])`
-/

namespace A276843.P8872365414778207902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A276843.P8872365414778207902

/-!
# A276844: Number of permutations of [n] such that for each cycle c the smallest integer interval containing all elements of c has at most ten elements.

The programs for A276844, there is no canonical definition to state claims against.
-/

/-! ## A276844.P7885977219927031607

`A276837(eq[10, A025581(n)])`
-/

namespace A276844.P7885977219927031607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A276844.P7885977219927031607

/-! ## A276844.P12676736639815997814

`A273697(A273730(A273731(n))+n)`
-/

namespace A276844.P12676736639815997814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273697 (A273730 (A273731 n).toNat + (n : ℤ)).toNat

end

end A276844.P12676736639815997814

/-!
# A276847: Expansion of eta(q^2) * eta(q^4) * eta(q^6) * eta(q^12) in powers of q.

The programs for A276847, there is no canonical definition to state claims against.
-/

/-! ## A276847.P7673272145706027831

`A087960(n)*A271231(n+1)`
-/

namespace A276847.P7673272145706027831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 n * A271231 (n + 1)

end

end A276847.P7673272145706027831

/-! ## A276847.P14782652419137021132

`Δ[A088748(n)]*A271231(n+1)`
-/

namespace A276847.P14782652419137021132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088748 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A271231 (n + 1)

end

end A276847.P14782652419137021132

/-! ## A276847.P373781891353689846

`A034947(1+n)*A271231(n+1)`
-/

namespace A276847.P373781891353689846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (1 + n) * A271231 (n + 1)

end

end A276847.P373781891353689846

/-! ## A276847.P8973010278352114493

`A209615(n+1)*A271231(n+1)`
-/

namespace A276847.P8973010278352114493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209615 (n + 1) * A271231 (n + 1)

end

end A276847.P8973010278352114493

/-! ## A276847.P14780390908641108941

`(1-A083220(n)+n)*A271231(n+1)`
-/

namespace A276847.P14780390908641108941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A083220 n + (n : ℤ)) * A271231 (n + 1)

end

end A276847.P14780390908641108941

/-! ## A276847.P14172964927203935433

`(A088748(n+1)-A088748(2*n))*A271231(n+1)`
-/

namespace A276847.P14172964927203935433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A088748 (n + 1) - A088748 (2 * n)) * A271231 (n + 1)

end

end A276847.P14172964927203935433

/-!
# A276848: For a lesser p of twin primes, let B_(p+2) and B_p be sequences defined as A159559, but with initial terms p+2 and p respectively. The sequence lists p for which all differences B_(p+2)(n)-B_p(n)<=6.

The programs for A276848, there is no canonical definition to state claims against.
-/

/-! ## A276848.P10919225412526310909

`p?[A277118(n+2)+A001359(n+1)]`
-/

namespace A276848.P10919225412526310909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277118 (n + 2) + A001359 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276848.P10919225412526310909

/-! ## A276848.P12559222501641977133

`record[gcd(A144834(n+1)+1, A277118(n+2))]`
-/

namespace A276848.P12559222501641977133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A144834 (n + 1) + 1) (A277118 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276848.P12559222501641977133

/-! ## A276848.P15812220041765970704

`record[A020639(A277118(n+2)+A001359(n+1))]`
-/

namespace A276848.P15812220041765970704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A277118 (n + 2) + A001359 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276848.P15812220041765970704

/-! ## A276848.P12360853015697462486

`p?[A277118(n+2)+A000040(A029707(n+1))]`
-/

namespace A276848.P12360853015697462486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277118 (n + 2) + A000040 (A029707 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276848.P12360853015697462486

/-! ## A276848.P3644009898465970954

`p?[A277255(A029707(n+1))+A001359(n+1)]`
-/

namespace A276848.P3644009898465970954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277255 (A029707 (n + 1)).toNat + A001359 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276848.P3644009898465970954

/-!
# A276849: a(0) = 5, a(1) = 2; for n>1, a(n) = 2*a(n-1) + a(n-2).

The programs for A276849, the canonical program `A276849.P10707332101065188361` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276849 has offset 0).

The definition of A276849 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(n-2)` (program `A276849.P10707332101065188361`, by `A276849.P10707332101065188361.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A276849.P11339365713105060964

`ogf((5-8x)/(1-2x-x^2))`
-/

namespace A276849.P11339365713105060964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -8] [1, -2, -1] n

end

end A276849.P11339365713105060964

namespace A276849

/-- `ogf((5-8x)/(1-2x-x^2))` -/
def P11339365713105060964.Spec : Prop :=
  ∀ n, P11339365713105060964.a n = A276849 n

/-- Found by the tactic `generating_function`. -/
theorem P11339365713105060964.correct : P11339365713105060964.Spec := by
  sequence_tactic Tactics.generating_function [A276849] [A276849.P11339365713105060964.a, A276849.P10707332101065188361.a] [] {numerator := [5, -8], denominator := [1, -2, -1], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A276849

/-! ## A276849.P10707332101065188361

`2*a(n-1)+a(n-2)` with `a(0)=5, a(1)=2`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276849

/-- `2*a(n-1)+a(n-2)` -/
def P10707332101065188361.Spec : Prop :=
  ∀ n, (P10707332101065188361.a n : ℤ) = A276849 n

theorem P10707332101065188361.correct : P10707332101065188361.Spec := by
  intro n
  simp only [A276849]

end A276849

/-! ## A276849.P1643635100043695134

`a(n-1)+a(n-1)+a(n-2)` with `a(0)=5, a(1)=2`
-/

namespace A276849.P1643635100043695134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 2] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 2))

end

end A276849.P1643635100043695134

namespace A276849

/-- `a(n-1)+a(n-1)+a(n-2)` -/
def P1643635100043695134.Spec : Prop :=
  ∀ n, (P1643635100043695134.a n : ℤ) = A276849 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1643635100043695134.correct : P1643635100043695134.Spec := by
  sequence_tactic Tactics.unfold_ring [A276849] [A276849.P1643635100043695134.a, A276849.P10707332101065188361.a] []

end A276849

/-! ## A276849.P2391247028503811111

`2-(2*(1-a(n-1))-a(n-2))` with `a(0)=5, a(1)=2`
-/

namespace A276849.P2391247028503811111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 2] fun n a =>
  2 - (2 * (1 - a (n - 1)) - a (n - 2))

end

end A276849.P2391247028503811111

namespace A276849

/-- `2-(2*(1-a(n-1))-a(n-2))` -/
def P2391247028503811111.Spec : Prop :=
  ∀ n, P2391247028503811111.a n = A276849 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2391247028503811111.correct : P2391247028503811111.Spec := by
  sequence_tactic Tactics.keepers_merged [A276849] [A276849.P2391247028503811111.a, A276849.P10707332101065188361.a] []

end A276849

/-! ## A276849.P2333152915060031464

`a(n-2)-a(n-1)/(1/2-1)` with `a(0)=5, a(1)=2`
-/

namespace A276849.P2333152915060031464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 2] fun n a =>
  a (n - 2) - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A276849.P2333152915060031464

namespace A276849

/-- `a(n-2)-a(n-1)/(1/2-1)` -/
def P2333152915060031464.Spec : Prop :=
  ∀ n, P2333152915060031464.a n = (A276849 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2333152915060031464.correct : P2333152915060031464.Spec := by
  sequence_tactic Tactics.offset_window_closers [A276849] [A276849.P2333152915060031464.a, A276849.P10707332101065188361.a] []

end A276849

/-! ## A276849.P6430488361262692706

`A048694(n)-A221174(n)`
-/

namespace A276849.P6430488361262692706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048694 n - A221174 n

end

end A276849.P6430488361262692706

namespace A276849

/-- `A048694(n)-A221174(n)` -/
def P6430488361262692706.Spec : Prop :=
  ∀ n, P6430488361262692706.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6430488361262692706.correct : P6430488361262692706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P6430488361262692706.a, A276849.P10707332101065188361.a] [A048694, A048694.P15724250820898679982.a, A221174, A221174.P4972038113141812308.a]

end A276849

/-! ## A276849.P8225989487432325307

`A000129(n)+Δ[A221172(n)]`
-/

namespace A276849.P8225989487432325307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n + (f1 (n + 1) - f1 n)

end

end A276849.P8225989487432325307

namespace A276849

/-- `A000129(n)+Δ[A221172(n)]` -/
def P8225989487432325307.Spec : Prop :=
  ∀ n, P8225989487432325307.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8225989487432325307.correct : P8225989487432325307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P8225989487432325307.f1, A276849.P8225989487432325307.a, A276849.P10707332101065188361.a] [A000129, A000129.P3563729298025900801.a, A221172, A221172.P17748078903909291642.a]

end A276849

/-! ## A276849.P6738629624660659819

`A002203(n+1)-A221173(n)`
-/

namespace A276849.P6738629624660659819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (n + 1) - A221173 n

end

end A276849.P6738629624660659819

namespace A276849

/-- `A002203(n+1)-A221173(n)` -/
def P6738629624660659819.Spec : Prop :=
  ∀ n, P6738629624660659819.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6738629624660659819.correct : P6738629624660659819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P6738629624660659819.a, A276849.P10707332101065188361.a] [A002203, A002203.P17775519618444720850.a, A221173, A221173.P527901785213544140.a]

end A276849

/-! ## A276849.P2981322613737748943

`A135532(n+1)-A221172(n)`
-/

namespace A276849.P2981322613737748943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135532 (n + 1) - A221172 n

end

end A276849.P2981322613737748943

namespace A276849

/-- `A135532(n+1)-A221172(n)` -/
def P2981322613737748943.Spec : Prop :=
  ∀ n, P2981322613737748943.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2981322613737748943.correct : P2981322613737748943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P2981322613737748943.a, A276849.P10707332101065188361.a] [A135532, A135532.P12657360719891866015.a, A221172, A221172.P17748078903909291642.a]

end A276849

/-! ## A276849.P3963850828756762088

`A221173(n+1)-A135532(n)`
-/

namespace A276849.P3963850828756762088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221173 (n + 1) - A135532 n

end

end A276849.P3963850828756762088

namespace A276849

/-- `A221173(n+1)-A135532(n)` -/
def P3963850828756762088.Spec : Prop :=
  ∀ n, P3963850828756762088.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3963850828756762088.correct : P3963850828756762088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P3963850828756762088.a, A276849.P10707332101065188361.a] [A135532, A135532.P12657360719891866015.a, A221173, A221173.P527901785213544140.a]

end A276849

/-! ## A276849.P9198344440867481230

`2*A002203(n)-A078343(n)`
-/

namespace A276849.P9198344440867481230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002203 n - A078343 n

end

end A276849.P9198344440867481230

namespace A276849

/-- `2*A002203(n)-A078343(n)` -/
def P9198344440867481230.Spec : Prop :=
  ∀ n, P9198344440867481230.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9198344440867481230.correct : P9198344440867481230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P9198344440867481230.a, A276849.P10707332101065188361.a] [A002203, A002203.P17775519618444720850.a, A078343, A078343.P1646667795740139049.a]

end A276849

/-! ## A276849.P9916162712539754010

`A266504(2*n)+Δ[A078343(n)]`
-/

namespace A276849.P9916162712539754010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078343 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266504 (2 * n) + (f1 (n + 1) - f1 n)

end

end A276849.P9916162712539754010

namespace A276849

/-- `A266504(2*n)+Δ[A078343(n)]` -/
def P9916162712539754010.Spec : Prop :=
  ∀ n, P9916162712539754010.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9916162712539754010.correct : P9916162712539754010.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P9916162712539754010.f1, A276849.P9916162712539754010.a, A276849.P10707332101065188361.a] [A078343, A078343.P1646667795740139049.a, A266504, A266504.P10630628196492703254.a]

end A276849

/-! ## A276849.P5642790787712135128

`A221173(n+1)-A266505(2*n)`
-/

namespace A276849.P5642790787712135128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221173 (n + 1) - A266505 (2 * n)

end

end A276849.P5642790787712135128

namespace A276849

/-- `A221173(n+1)-A266505(2*n)` -/
def P5642790787712135128.Spec : Prop :=
  ∀ n, P5642790787712135128.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5642790787712135128.correct : P5642790787712135128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P5642790787712135128.a, A276849.P10707332101065188361.a] [A221173, A221173.P527901785213544140.a, A266505, A266505.P4340666111786564972.a]

end A276849

/-! ## A276849.P8642876716392223406

`Δ[A000129(n)]+A048655(n)-A221173(n)`
-/

namespace A276849.P8642876716392223406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A048655 n - A221173 n)

end

end A276849.P8642876716392223406

namespace A276849

/-- `Δ[A000129(n)]+A048655(n)-A221173(n)` -/
def P8642876716392223406.Spec : Prop :=
  ∀ n, P8642876716392223406.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8642876716392223406.correct : P8642876716392223406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P8642876716392223406.f1, A276849.P8642876716392223406.a, A276849.P10707332101065188361.a] [A000129, A000129.P3563729298025900801.a, A048655, A048655.P1606543997500894648.a, A221173, A221173.P527901785213544140.a]

end A276849

/-! ## A276849.P5340252449031967421

`A000129(n+1)+A048654(n)-A221173(n)`
-/

namespace A276849.P5340252449031967421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A048654 n - A221173 n)

end

end A276849.P5340252449031967421

namespace A276849

/-- `A000129(n+1)+A048654(n)-A221173(n)` -/
def P5340252449031967421.Spec : Prop :=
  ∀ n, P5340252449031967421.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5340252449031967421.correct : P5340252449031967421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P5340252449031967421.a, A276849.P10707332101065188361.a] [A000129, A000129.P3563729298025900801.a, A048654, A048654.P7288807868170625605.a, A221173, A221173.P527901785213544140.a]

end A276849

/-! ## A276849.P2707810716604981727

`A221173(n+1)-(A078343(n)+A000129(n))`
-/

namespace A276849.P2707810716604981727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221173 (n + 1) - (A078343 n + A000129 n)

end

end A276849.P2707810716604981727

namespace A276849

/-- `A221173(n+1)-(A078343(n)+A000129(n))` -/
def P2707810716604981727.Spec : Prop :=
  ∀ n, P2707810716604981727.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2707810716604981727.correct : P2707810716604981727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P2707810716604981727.a, A276849.P10707332101065188361.a] [A000129, A000129.P3563729298025900801.a, A078343, A078343.P1646667795740139049.a, A221173, A221173.P527901785213544140.a]

end A276849

/-! ## A276849.P12517813909222589352

`A221172(n+1)+A000129(n)-A221172(n)`
-/

namespace A276849.P12517813909222589352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 (n + 1) + (A000129 n - A221172 n)

end

end A276849.P12517813909222589352

namespace A276849

/-- `A221172(n+1)+A000129(n)-A221172(n)` -/
def P12517813909222589352.Spec : Prop :=
  ∀ n, P12517813909222589352.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12517813909222589352.correct : P12517813909222589352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P12517813909222589352.a, A276849.P10707332101065188361.a] [A000129, A000129.P3563729298025900801.a, A221172, A221172.P17748078903909291642.a]

end A276849

/-! ## A276849.P10145110021546565641

`A221172(n+1)+A078343(n)-A221173(n)`
-/

namespace A276849.P10145110021546565641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 (n + 1) + (A078343 n - A221173 n)

end

end A276849.P10145110021546565641

namespace A276849

/-- `A221172(n+1)+A078343(n)-A221173(n)` -/
def P10145110021546565641.Spec : Prop :=
  ∀ n, P10145110021546565641.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10145110021546565641.correct : P10145110021546565641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P10145110021546565641.a, A276849.P10707332101065188361.a] [A078343, A078343.P1646667795740139049.a, A221172, A221172.P17748078903909291642.a, A221173, A221173.P527901785213544140.a]

end A276849

/-! ## A276849.P14724455273845070478

`A221172(n+1)+A221172(n)-A221174(n)`
-/

namespace A276849.P14724455273845070478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 (n + 1) + (A221172 n - A221174 n)

end

end A276849.P14724455273845070478

namespace A276849

/-- `A221172(n+1)+A221172(n)-A221174(n)` -/
def P14724455273845070478.Spec : Prop :=
  ∀ n, P14724455273845070478.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14724455273845070478.correct : P14724455273845070478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P14724455273845070478.a, A276849.P10707332101065188361.a] [A221172, A221172.P17748078903909291642.a, A221174, A221174.P4972038113141812308.a]

end A276849

/-! ## A276849.P4203561555282564626

`A221172(n+1)+A221173(n)-A221175(n)`
-/

namespace A276849.P4203561555282564626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 (n + 1) + (A221173 n - A221175 n)

end

end A276849.P4203561555282564626

namespace A276849

/-- `A221172(n+1)+A221173(n)-A221175(n)` -/
def P4203561555282564626.Spec : Prop :=
  ∀ n, P4203561555282564626.a n = A276849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4203561555282564626.correct : P4203561555282564626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276849] [A276849.P4203561555282564626.a, A276849.P10707332101065188361.a] [A221172, A221172.P17748078903909291642.a, A221173, A221173.P527901785213544140.a, A221175, A221175.P10304542904889826448.a]

end A276849

/-!
# A276852: Number of positive walks with n steps {-3,-2,-1,1,2,3} starting at the origin, ending at altitude 1, and staying strictly above the x-axis.

The programs for A276852, there is no canonical definition to state claims against.
-/

/-! ## A276852.P10261609277823463173

`A226190(floor(3*(4*n-2)*a(n-1)/(n+2)))` with `a(0)=0, a(1)=1`
-/

namespace A276852.P10261609277823463173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A226190 ⌊(3 * (((4 * n : ℤ) - 2) * a (n - 1)) : ℚ) / (n + 2 : ℚ)⌋.toNat

end

end A276852.P10261609277823463173

/-! ## A276852.P12341347323963694876

`A060715(A369267(n))`
-/

namespace A276852.P12341347323963694876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (A369267 n).toNat

end

end A276852.P12341347323963694876

/-! ## A276852.P855164167872069290

`A072114(A286761(n))+n`
-/

namespace A276852.P855164167872069290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072114 (A286761 n).toNat + (n : ℤ)

end

end A276852.P855164167872069290

/-!
# A276853: Beatty sequence for 2*e.

The programs for A276853, the canonical program `A276853.P13809500962673387750` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276853 has offset 0).

The definition of A276853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276853.P13809500962673387750

`floor(2*e*n)`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276853

/-- `floor(2*e*n)` -/
def P13809500962673387750.Spec : Prop :=
  ∀ n, P13809500962673387750.a n = A276853 n

theorem P13809500962673387750.correct : P13809500962673387750.Spec := by
  intro n
  simp only [A276853]

end A276853

/-! ## A276853.P10298019277063091394

`fp[cosh(log(n+1))/e]`
-/

namespace A276853.P10298019277063091394
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cosh (Real.log (n + 1 : ℝ)) / Real.exp 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A276853.P10298019277063091394

namespace A276853

/-- `fp[cosh(log(n+1))/e]` -/
def P10298019277063091394.Spec : Prop :=
  ∀ n, (P10298019277063091394.a n : ℤ) = A276853 n

end A276853

/-! ## A276853.P3428016304790223018

`A022843(n)+round(e*n)`
-/

namespace A276853.P3428016304790223018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 n + SequenceMachineLib.roundAway (Real.exp 1 * (n : ℝ))

end

end A276853.P3428016304790223018

namespace A276853

/-- `A022843(n)+round(e*n)` -/
def P3428016304790223018.Spec : Prop :=
  ∀ n, P3428016304790223018.a n = A276853 n

end A276853

/-! ## A276853.P10783594236073036928

`A022852(n)+A022843(n)`
-/

namespace A276853.P10783594236073036928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022852 n + A022843 n

end

end A276853.P10783594236073036928

namespace A276853

/-- `A022852(n)+A022843(n)` -/
def P10783594236073036928.Spec : Prop :=
  ∀ n, P10783594236073036928.a n = A276853 n

end A276853

/-! ## A276853.P1212637918628286330

`A008588(n)-A195182(n)`
-/

namespace A276853.P1212637918628286330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 n - A195182 n

end

end A276853.P1212637918628286330

namespace A276853

/-- `A008588(n)-A195182(n)` -/
def P1212637918628286330.Spec : Prop :=
  ∀ n, P1212637918628286330.a n = A276853 n

/-- Found by the tactic `unfold_references`. -/
theorem P1212637918628286330.correct : P1212637918628286330.Spec := by
  sequence_tactic Tactics.unfold_references [A276853] [A276853.P1212637918628286330.a, A276853.P13809500962673387750.a] [A008588, A008588.P12386450284809463491.a, A195182, A195182.P2082398744835701677.a] {features := []}

end A276853

/-! ## A276853.P18281681393934119907

`∑[A276860(n+1)]-A276860(n+1)`
-/

namespace A276853.P18281681393934119907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276860 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A276860 (n + 1)

end

end A276853.P18281681393934119907

namespace A276853

/-- `∑[A276860(n+1)]-A276860(n+1)` -/
def P18281681393934119907.Spec : Prop :=
  ∀ n, P18281681393934119907.a n = A276853 n

end A276853

/-! ## A276853.P898106934410826729

`A022843(2*n)`
-/

namespace A276853.P898106934410826729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (2 * n)

end

end A276853.P898106934410826729

namespace A276853

/-- `A022843(2*n)` -/
def P898106934410826729.Spec : Prop :=
  ∀ n, P898106934410826729.a n = A276853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P898106934410826729.correct : P898106934410826729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276853] [A276853.P898106934410826729.a, A276853.P13809500962673387750.a] [A022843, A022843.P5357273111751487291.a]

end A276853

/-! ## A276853.P11175196693646332719

`record[floor(n*exp(A327767(n+1)))]`
-/

namespace A276853.P11175196693646332719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.exp (A327767 (n + 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276853.P11175196693646332719

namespace A276853

/-- `record[floor(n*exp(A327767(n+1)))]` -/
def P11175196693646332719.Spec : Prop :=
  ∀ n, P11175196693646332719.a n = A276853 n

end A276853

/-! ## A276853.P12871846404558309587

`A121384(2*n)+A057428(n)`
-/

namespace A276853.P12871846404558309587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121384 (2 * n) + A057428 n

end

end A276853.P12871846404558309587

namespace A276853

/-- `A121384(2*n)+A057428(n)` -/
def P12871846404558309587.Spec : Prop :=
  ∀ n, P12871846404558309587.a n = A276853 n

end A276853

/-! ## A276853.P15942831964021366911

`A121384(2*n)-A057427(n)`
-/

namespace A276853.P15942831964021366911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121384 (2 * n) - A057427 n

end

end A276853.P15942831964021366911

namespace A276853

/-- `A121384(2*n)-A057427(n)` -/
def P15942831964021366911.Spec : Prop :=
  ∀ n, P15942831964021366911.a n = A276853 n

end A276853

/-! ## A276853.P13614289840691828852

`A121384(2*n)-A057428(2*n)²`
-/

namespace A276853.P13614289840691828852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121384 (2 * n) - A057428 (2 * n) ^ 2

end

end A276853.P13614289840691828852

namespace A276853

/-- `A121384(2*n)-A057428(2*n)²` -/
def P13614289840691828852.Spec : Prop :=
  ∀ n, P13614289840691828852.a n = A276853 n

end A276853

/-! ## A276853.P1668890138233392593

`A209229(2*n+1)+A121384(2*n)-1`
-/

namespace A276853.P1668890138233392593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (2 * n + 1) + (A121384 (2 * n) - 1)

end

end A276853.P1668890138233392593

namespace A276853

/-- `A209229(2*n+1)+A121384(2*n)-1` -/
def P1668890138233392593.Spec : Prop :=
  ∀ n, P1668890138233392593.a n = A276853 n

end A276853

/-!
# A276854: Beatty sequence for 1 + sqrt(5).

The programs for A276854, the canonical program `A276854.P5259982047319367675` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276854 has offset 0).

The definition of A276854 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276854.P5259982047319367675

`floor(n*(1+sqrt(5)))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276854

/-- `floor(n*(1+sqrt(5)))` -/
def P5259982047319367675.Spec : Prop :=
  ∀ n, P5259982047319367675.a n = A276854 n

theorem P5259982047319367675.correct : P5259982047319367675.Spec := by
  intro n
  simp only [A276854]

end A276854

/-! ## A276854.P17245159917445025085

`fp[ceil((n+1)/ϕ)/2]`
-/

namespace A276854.P17245159917445025085
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(n + 1 : ℝ) / Real.goldenRatio⌉ : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A276854.P17245159917445025085

namespace A276854

/-- `fp[ceil((n+1)/ϕ)/2]` -/
def P17245159917445025085.Spec : Prop :=
  ∀ n, (P17245159917445025085.a n : ℤ) = A276854 n

end A276854

/-! ## A276854.P14867292783217197867

`record[floor(ϕ*and(n+1, n))]`
-/

namespace A276854.P14867292783217197867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (Nat.land (n + 1) n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276854.P14867292783217197867

namespace A276854

/-- `record[floor(ϕ*and(n+1, n))]` -/
def P14867292783217197867.Spec : Prop :=
  ∀ n, P14867292783217197867.a n = A276854 n

end A276854

/-! ## A276854.P12661572822730665392

`record[floor(and(n, n-1)*ϕ)]`
-/

namespace A276854.P12661572822730665392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.land (n : ℤ) ((n : ℤ) - 1) : ℝ) * Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276854.P12661572822730665392

namespace A276854

/-- `record[floor(and(n, n-1)*ϕ)]` -/
def P12661572822730665392.Spec : Prop :=
  ∀ n, P12661572822730665392.a n = A276854 n

end A276854

/-! ## A276854.P9059916547399246472

`row(C(ceil(2*ϕ*n), 2))`
-/

namespace A276854.P9059916547399246472
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose ⌈2 * (Real.goldenRatio * (n : ℝ))⌉.toNat 2)

end

end A276854.P9059916547399246472

namespace A276854

/-- `row(C(ceil(2*ϕ*n), 2))` -/
def P9059916547399246472.Spec : Prop :=
  ∀ n, (P9059916547399246472.a n : ℤ) = A276854 n

end A276854

/-! ## A276854.P732811529275695197

`record[(-1)^n*floor(ϕ*n)]`
-/

namespace A276854.P732811529275695197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ⌊Real.goldenRatio * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276854.P732811529275695197

namespace A276854

/-- `record[(-1)^n*floor(ϕ*n)]` -/
def P732811529275695197.Spec : Prop :=
  ∀ n, P732811529275695197.a n = A276854 n

end A276854

/-! ## A276854.P14958203190200125600

`floor(n*ϕ^3)-gcd(n, n)`
-/

namespace A276854.P14958203190200125600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 3⌋ - (Nat.gcd n n : ℤ)

end

end A276854.P14958203190200125600

namespace A276854

/-- `floor(n*ϕ^3)-gcd(n, n)` -/
def P14958203190200125600.Spec : Prop :=
  ∀ n, P14958203190200125600.a n = A276854 n

end A276854

/-! ## A276854.P7175935351774597821

`floor(2*ϕ*n)%(n+1)²`
-/

namespace A276854.P7175935351774597821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * (Real.goldenRatio * (n : ℝ))⌋ ((n + 1) ^ 2 : ℤ)

end

end A276854.P7175935351774597821

namespace A276854

/-- `floor(2*ϕ*n)%(n+1)²` -/
def P7175935351774597821.Spec : Prop :=
  ∀ n, P7175935351774597821.a n = A276854 n

end A276854

/-! ## A276854.P8378882501336774780

`ceil((ϕ-acot(2*n))*2*n)`
-/

namespace A276854.P8378882501336774780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.goldenRatio - SequenceMachineLib.acot (2 * n : ℝ)) * (2 * n : ℝ)⌉

end

end A276854.P8378882501336774780

namespace A276854

/-- `ceil((ϕ-acot(2*n))*2*n)` -/
def P8378882501336774780.Spec : Prop :=
  ∀ n, P8378882501336774780.a n = A276854 n

end A276854

/-! ## A276854.P7190939856872970443

`floor(2*n*ϕ)+C(n, n+1)`
-/

namespace A276854.P7190939856872970443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℝ) * Real.goldenRatio⌋ + (Nat.choose n (n + 1) : ℤ)

end

end A276854.P7190939856872970443

namespace A276854

/-- `floor(2*n*ϕ)+C(n, n+1)` -/
def P7190939856872970443.Spec : Prop :=
  ∀ n, P7190939856872970443.a n = A276854 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P7190939856872970443.correct : P7190939856872970443.Spec := by
  sequence_tactic Tactics.unfold_norm_num [A276854] [A276854.P7190939856872970443.a, A276854.P5259982047319367675.a] []

end A276854

/-! ## A276854.P14205517284839077879

`fp[2*n/ϕ-n]-(n+1)`
-/

namespace A276854.P14205517284839077879
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * n : ℝ) / Real.goldenRatio - (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ) - (n + 1 : ℤ)

end

end A276854.P14205517284839077879

namespace A276854

/-- `fp[2*n/ϕ-n]-(n+1)` -/
def P14205517284839077879.Spec : Prop :=
  ∀ n, P14205517284839077879.a n = A276854 n

end A276854

/-! ## A276854.P8273325115916386286

`comp[(1+floor((1+n)/ϕ))%2+n]`
-/

namespace A276854.P8273325115916386286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + ⌊(1 + n : ℝ) / Real.goldenRatio⌋) 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276854.P8273325115916386286

namespace A276854

/-- `comp[(1+floor((1+n)/ϕ))%2+n]` -/
def P8273325115916386286.Spec : Prop :=
  ∀ n, (P8273325115916386286.a n : ℤ) = A276854 n

end A276854

/-! ## A276854.P14090369230006128243

`A004976(n)-n`
-/

namespace A276854.P14090369230006128243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004976 n - (n : ℤ)

end

end A276854.P14090369230006128243

namespace A276854

/-- `A004976(n)-n` -/
def P14090369230006128243.Spec : Prop :=
  ∀ n, P14090369230006128243.a n = A276854 n

end A276854

/-! ## A276854.P15180597137611563968

`4*n-A195172(n)`
-/

namespace A276854.P15180597137611563968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - A195172 n

end

end A276854.P15180597137611563968

namespace A276854

/-- `4*n-A195172(n)` -/
def P15180597137611563968.Spec : Prop :=
  ∀ n, P15180597137611563968.a n = A276854 n

/-- Found by the tactic `unfold_references`. -/
theorem P15180597137611563968.correct : P15180597137611563968.Spec := by
  sequence_tactic Tactics.unfold_references [A276854] [A276854.P15180597137611563968.a, A276854.P5259982047319367675.a] [A195172, A195172.P3774427057211869333.a] {features := ["sqrt"]}

end A276854

/-! ## A276854.P14549536269055004378

`5*n-A195173(n)`
-/

namespace A276854.P14549536269055004378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - A195173 n

end

end A276854.P14549536269055004378

namespace A276854

/-- `5*n-A195173(n)` -/
def P14549536269055004378.Spec : Prop :=
  ∀ n, P14549536269055004378.a n = A276854 n

/-- Found by the tactic `unfold_references`. -/
theorem P14549536269055004378.correct : P14549536269055004378.Spec := by
  sequence_tactic Tactics.unfold_references [A276854] [A276854.P14549536269055004378.a, A276854.P5259982047319367675.a] [A195173, A195173.P5525217484699142708.a] {features := ["sqrt"]}

end A276854

/-! ## A276854.P12157120751256530177

`comp[A001962(n+1)]+2*n`
-/

namespace A276854.P12157120751256530177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2 * n

end

end A276854.P12157120751256530177

namespace A276854

/-- `comp[A001962(n+1)]+2*n` -/
def P12157120751256530177.Spec : Prop :=
  ∀ n, (P12157120751256530177.a n : ℤ) = A276854 n

end A276854

/-! ## A276854.P6149257751023710380

`comp[A001950(n+1)]+round(ϕ*n)`
-/

namespace A276854.P6149257751023710380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) + SequenceMachineLib.roundAway (Real.goldenRatio * (n : ℝ))

end

end A276854.P6149257751023710380

namespace A276854

/-- `comp[A001950(n+1)]+round(ϕ*n)` -/
def P6149257751023710380.Spec : Prop :=
  ∀ n, P6149257751023710380.a n = A276854 n

end A276854

/-! ## A276854.P1279390530207817641

`comp[A001950(2*(n+1))]+n+n`
-/

namespace A276854.P1279390530207817641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + n + n

end

end A276854.P1279390530207817641

namespace A276854

/-- `comp[A001950(2*(n+1))]+n+n` -/
def P1279390530207817641.Spec : Prop :=
  ∀ n, (P1279390530207817641.a n : ℤ) = A276854 n

end A276854

/-! ## A276854.P13977168870611566320

`A060143(n)+A004937(n)`
-/

namespace A276854.P13977168870611566320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 n + A004937 n

end

end A276854.P13977168870611566320

namespace A276854

/-- `A060143(n)+A004937(n)` -/
def P13977168870611566320.Spec : Prop :=
  ∀ n, P13977168870611566320.a n = A276854 n

end A276854

/-! ## A276854.P877182864917983670

`A066096(n)+A007067(n)`
-/

namespace A276854.P877182864917983670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066096 n + A007067 n

end

end A276854.P877182864917983670

namespace A276854

/-- `A066096(n)+A007067(n)` -/
def P877182864917983670.Spec : Prop :=
  ∀ n, P877182864917983670.a n = A276854 n

end A276854

/-!
# A276855: Beatty sequence for (3 + golden ratio).

The programs for A276855, the canonical program `A276855.P14166486863681248170` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276855 has offset 0).

The definition of A276855 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276855.P14166486863681248170

`floor(n*(7+sqrt(5))/2)`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276855

/-- `floor(n*(7+sqrt(5))/2)` -/
def P14166486863681248170.Spec : Prop :=
  ∀ n, P14166486863681248170.a n = A276855 n

theorem P14166486863681248170.correct : P14166486863681248170.Spec := by
  intro n
  simp only [A276855]

end A276855

/-! ## A276855.P12003668778226424310

`fp[C(n+1, n)/(ϕ+3)]`
-/

namespace A276855.P12003668778226424310
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) n : ℝ) / (Real.goldenRatio + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A276855.P12003668778226424310

namespace A276855

/-- `fp[C(n+1, n)/(ϕ+3)]` -/
def P12003668778226424310.Spec : Prop :=
  ∀ n, (P12003668778226424310.a n : ℤ) = A276855 n

end A276855

/-! ## A276855.P17828400954404033047

`floor(ϕ*n)+lcm(n, 3*n)`
-/

namespace A276855.P17828400954404033047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋ + (Nat.lcm n (3 * n) : ℤ)

end

end A276855.P17828400954404033047

namespace A276855

/-- `floor(ϕ*n)+lcm(n, 3*n)` -/
def P17828400954404033047.Spec : Prop :=
  ∀ n, P17828400954404033047.a n = A276855 n

end A276855

/-! ## A276855.P4811605535941730286

`floor(n*(ϕ+3))%∑[n+3]`
-/

namespace A276855.P4811605535941730286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℝ) * (Real.goldenRatio + 3)⌋ ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A276855.P4811605535941730286

namespace A276855

/-- `floor(n*(ϕ+3))%∑[n+3]` -/
def P4811605535941730286.Spec : Prop :=
  ∀ n, P4811605535941730286.a n = A276855 n

end A276855

/-! ## A276855.P14388945039728022761

`eq[2, runs[floor(n/ϕ)]]+3*n`
-/

namespace A276855.P14388945039728022761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3 * n

end

end A276855.P14388945039728022761

namespace A276855

/-- `eq[2, runs[floor(n/ϕ)]]+3*n` -/
def P14388945039728022761.Spec : Prop :=
  ∀ n, (P14388945039728022761.a n : ℤ) = A276855 n

end A276855

/-! ## A276855.P18407523514907874362

`fp[(2*n+1-n)/(ϕ+3)]`
-/

namespace A276855.P18407523514907874362
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1 : ℤ) - (n : ℤ) : ℝ) / (Real.goldenRatio + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A276855.P18407523514907874362

namespace A276855

/-- `fp[(2*n+1-n)/(ϕ+3)]` -/
def P18407523514907874362.Spec : Prop :=
  ∀ n, (P18407523514907874362.a n : ℤ) = A276855 n

end A276855

/-! ## A276855.P18385107798600225439

`ceil(ϕ*n)%(n+1)+4*n`
-/

namespace A276855.P18385107798600225439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.goldenRatio * (n : ℝ)⌉ (n + 1 : ℤ) + (4 * n : ℤ)

end

end A276855.P18385107798600225439

namespace A276855

/-- `ceil(ϕ*n)%(n+1)+4*n` -/
def P18385107798600225439.Spec : Prop :=
  ∀ n, P18385107798600225439.a n = A276855 n

end A276855

/-! ## A276855.P12769545485524416038

`A066096(n)+3*n`
-/

namespace A276855.P12769545485524416038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066096 n + (3 * n : ℤ)

end

end A276855.P12769545485524416038

namespace A276855

/-- `A066096(n)+3*n` -/
def P12769545485524416038.Spec : Prop :=
  ∀ n, P12769545485524416038.a n = A276855 n

end A276855

/-! ## A276855.P16332162743121460833

`A060143(n)+4*n`
-/

namespace A276855.P16332162743121460833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 n + (4 * n : ℤ)

end

end A276855.P16332162743121460833

namespace A276855

/-- `A060143(n)+4*n` -/
def P16332162743121460833.Spec : Prop :=
  ∀ n, P16332162743121460833.a n = A276855 n

end A276855

/-! ## A276855.P9550797790261264764

`6*n-A195121(n)`
-/

namespace A276855.P9550797790261264764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n : ℤ) - A195121 n

end

end A276855.P9550797790261264764

namespace A276855

/-- `6*n-A195121(n)` -/
def P9550797790261264764.Spec : Prop :=
  ∀ n, P9550797790261264764.a n = A276855 n

end A276855

/-! ## A276855.P3977606391923951819

`A214971(n+1)+n-1`
-/

namespace A276855.P3977606391923951819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214971 (n + 1) + ((n : ℤ) - 1)

end

end A276855.P3977606391923951819

namespace A276855

/-- `A214971(n+1)+n-1` -/
def P3977606391923951819.Spec : Prop :=
  ∀ n, P3977606391923951819.a n = A276855 n

end A276855

/-! ## A276855.P8702940554901746249

`A284624(n+1)-2+n`
-/

namespace A276855.P8702940554901746249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284624 (n + 1) - 2 + (n : ℤ)

end

end A276855.P8702940554901746249

namespace A276855

/-- `A284624(n+1)-2+n` -/
def P8702940554901746249.Spec : Prop :=
  ∀ n, P8702940554901746249.a n = A276855 n

end A276855

/-! ## A276855.P7729399313362092213

`5*n-A189663(n+1)`
-/

namespace A276855.P7729399313362092213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - A189663 (n + 1)

end

end A276855.P7729399313362092213

namespace A276855

/-- `5*n-A189663(n+1)` -/
def P7729399313362092213.Spec : Prop :=
  ∀ n, P7729399313362092213.a n = A276855 n

end A276855

/-! ## A276855.P3180263484195661626

`n-1+A026352(n)+n`
-/

namespace A276855.P3180263484195661626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 + (A026352 n + (n : ℤ))

end

end A276855.P3180263484195661626

namespace A276855

/-- `n-1+A026352(n)+n` -/
def P3180263484195661626.Spec : Prop :=
  ∀ n, P3180263484195661626.a n = A276855 n

end A276855

/-!
# A276856: First differences of the Beatty sequence A022840 for sqrt(6).

The programs for A276856, the canonical program `A276856.P5444231099939194336` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276856 has offset 1).

The definition of A276856 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276856.P5444231099939194336

`Δ[floor(sqrt(6)*n)]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276856

/-- `Δ[floor(sqrt(6)*n)]` -/
def P5444231099939194336.Spec : Prop :=
  ∀ n, P5444231099939194336.a n = A276856 (n + 1)

theorem P5444231099939194336.correct : P5444231099939194336.Spec := by
  intro n
  simp only [A276856, Nat.add_sub_cancel]

end A276856

/-! ## A276856.P8515558180803317303

`runs[floor((n+1)/sqrt(6))]`
-/

namespace A276856.P8515558180803317303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.sqrt (6 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276856.P8515558180803317303

namespace A276856

/-- `runs[floor((n+1)/sqrt(6))]` -/
def P8515558180803317303.Spec : Prop :=
  ∀ n, (P8515558180803317303.a n : ℤ) = A276856 (n + 1)

end A276856

/-! ## A276856.P17539812216992593121

`∑{#}[n, C(n, #)*A325670(#+1)]`
-/

namespace A276856.P17539812216992593121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A325670 (k + 1)

end

end A276856.P17539812216992593121

namespace A276856

/-- `∑{#}[n, C(n, #)*A325670(#+1)]` -/
def P17539812216992593121.Spec : Prop :=
  ∀ n, P17539812216992593121.a n = A276856 (n + 1)

end A276856

/-! ## A276856.P11585716113075530740

`A085239(A229855(n+1))`
-/

namespace A276856.P11585716113075530740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085239 (A229855 (n + 1)).toNat

end

end A276856.P11585716113075530740

namespace A276856

/-- `A085239(A229855(n+1))` -/
def P11585716113075530740.Spec : Prop :=
  ∀ n, P11585716113075530740.a n = A276856 (n + 1)

end A276856

/-! ## A276856.P5546160143487665943

`A131294(A239059(n+2))`
-/

namespace A276856.P5546160143487665943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131294 (A239059 (n + 2)).toNat

end

end A276856.P5546160143487665943

namespace A276856

/-- `A131294(A239059(n+2))` -/
def P5546160143487665943.Spec : Prop :=
  ∀ n, P5546160143487665943.a n = A276856 (n + 1)

end A276856

/-!
# A276857: First differences of the Beatty sequence A022841 for sqrt(7).

The programs for A276857, the canonical program `A276857.P14729695427695350046` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276857 has offset 1).

The definition of A276857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276857.P15264682555568309841

`Δ[floor(sqrt(7)*n)]`
-/

namespace A276857.P15264682555568309841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (7 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276857.P15264682555568309841

namespace A276857

/-- `Δ[floor(sqrt(7)*n)]` -/
def P15264682555568309841.Spec : Prop :=
  ∀ n, P15264682555568309841.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P4489411633129665959

`runs[floor((1+n)/sqrt(7))]`
-/

namespace A276857.P4489411633129665959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.sqrt (7 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276857.P4489411633129665959

namespace A276857

/-- `runs[floor((1+n)/sqrt(7))]` -/
def P4489411633129665959.Spec : Prop :=
  ∀ n, (P4489411633129665959.a n : ℤ) = A276857 (n + 1)

end A276857

/-! ## A276857.P15243633447114187606

`runs[ceil((n+1)/sqrt(7))]+C(n, n+1)`
-/

namespace A276857.P15243633447114187606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (7 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + Nat.choose n (n + 1)

end

end A276857.P15243633447114187606

namespace A276857

/-- `runs[ceil((n+1)/sqrt(7))]+C(n, n+1)` -/
def P15243633447114187606.Spec : Prop :=
  ∀ n, (P15243633447114187606.a n : ℤ) = A276857 (n + 1)

end A276857

/-! ## A276857.P14729695427695350046

`a(Δ[A198084(n)])` with `a(0)=2, a(1)=3, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276857

/-- `a(Δ[A198084(n)])` -/
def P14729695427695350046.Spec : Prop :=
  ∀ n, (P14729695427695350046.a n : ℤ) = A276857 (n + 1)

theorem P14729695427695350046.correct : P14729695427695350046.Spec := by
  intro n
  simp only [A276857, Nat.add_sub_cancel]

end A276857

/-! ## A276857.P2387907682076393273

`A002034(Δ[floor(n*root(7, 2))])`
-/

namespace A276857.P2387907682076393273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (7 : ℝ) ^ (1 / (2 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (f1 (n + 1) - f1 n).toNat

end

end A276857.P2387907682076393273

namespace A276857

/-- `A002034(Δ[floor(n*root(7, 2))])` -/
def P2387907682076393273.Spec : Prop :=
  ∀ n, P2387907682076393273.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P7103066481760201239

`A166404(Δ[floor(n*root(7, 2))])`
-/

namespace A276857.P7103066481760201239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (7 : ℝ) ^ (1 / (2 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166404 (f1 (n + 1) - f1 n).toNat

end

end A276857.P7103066481760201239

namespace A276857

/-- `A166404(Δ[floor(n*root(7, 2))])` -/
def P7103066481760201239.Spec : Prop :=
  ∀ n, P7103066481760201239.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P15238241575550156957

`A000045(runs[ceil((n+1)/sqrt(7))]+1)`
-/

namespace A276857.P15238241575550156957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (7 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 1)

end

end A276857.P15238241575550156957

namespace A276857

/-- `A000045(runs[ceil((n+1)/sqrt(7))]+1)` -/
def P15238241575550156957.Spec : Prop :=
  ∀ n, P15238241575550156957.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P3838442114672349663

`(A000040(runs[ceil((n+1)/sqrt(7))]+1)-1)/2`
-/

namespace A276857.P3838442114672349663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (7 : ℝ)⌉

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 1) - 1 : ℚ) / 2

end

end A276857.P3838442114672349663

namespace A276857

/-- `(A000040(runs[ceil((n+1)/sqrt(7))]+1)-1)/2` -/
def P3838442114672349663.Spec : Prop :=
  ∀ n, P3838442114672349663.a n = (A276857 (n + 1) : ℚ)

end A276857

/-! ## A276857.P5876567621625941035

`Δ[A198084(n)]-A000007(n)`
-/

namespace A276857.P5876567621625941035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000007 n

end

end A276857.P5876567621625941035

namespace A276857

/-- `Δ[A198084(n)]-A000007(n)` -/
def P5876567621625941035.Spec : Prop :=
  ∀ n, P5876567621625941035.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P6185335286201287630

`Δ[A198084(n)]-A000056(n+1)%2`
-/

namespace A276857.P6185335286201287630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - Int.tmod (A000056 (n + 1)) 2

end

end A276857.P6185335286201287630

namespace A276857

/-- `Δ[A198084(n)]-A000056(n+1)%2` -/
def P6185335286201287630.Spec : Prop :=
  ∀ n, P6185335286201287630.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P148347579271823522

`A014963(A000007(n)+Δ[A198084(n)])`
-/

namespace A276857.P148347579271823522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A000007 n + (f1 (n + 1) - f1 n)).toNat

end

end A276857.P148347579271823522

namespace A276857

/-- `A014963(A000007(n)+Δ[A198084(n)])` -/
def P148347579271823522.Spec : Prop :=
  ∀ n, P148347579271823522.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P2876303967707278527

`A330545(A198084(n+1)%(A198084(n)+1)+1)`
-/

namespace A276857.P2876303967707278527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330545 (Int.tmod (A198084 (n + 1)) (A198084 n + 1) + 1).toNat

end

end A276857.P2876303967707278527

namespace A276857

/-- `A330545(A198084(n+1)%(A198084(n)+1)+1)` -/
def P2876303967707278527.Spec : Prop :=
  ∀ n, P2876303967707278527.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P15417785329180177768

`∑{#}[n, C(n, #)*A325672(#+1)]`
-/

namespace A276857.P15417785329180177768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A325672 (k + 1)

end

end A276857.P15417785329180177768

namespace A276857

/-- `∑{#}[n, C(n, #)*A325672(#+1)]` -/
def P15417785329180177768.Spec : Prop :=
  ∀ n, P15417785329180177768.a n = A276857 (n + 1)

end A276857

/-! ## A276857.P14681660699124359880

`A202306((n+1)²)-A202306(n²)`
-/

namespace A276857.P14681660699124359880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202306 ((n + 1) ^ 2) - A202306 (n ^ 2)

end

end A276857.P14681660699124359880

namespace A276857

/-- `A202306((n+1)²)-A202306(n²)` -/
def P14681660699124359880.Spec : Prop :=
  ∀ n, P14681660699124359880.a n = A276857 (n + 1)

end A276857

/-!
# A276858: First differences of the Beatty sequence A022842 for sqrt(8).

The programs for A276858, the canonical program `A276858.P4876479302285241086` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276858 has offset 1).

The definition of A276858 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276858.P17179975244985835216

`Δ[floor(sqrt(8)*n)]`
-/

namespace A276858.P17179975244985835216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (8 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276858.P17179975244985835216

namespace A276858

/-- `Δ[floor(sqrt(8)*n)]` -/
def P17179975244985835216.Spec : Prop :=
  ∀ n, P17179975244985835216.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P7993978872575975318

`runs[floor((1+n)/sqrt(8))]`
-/

namespace A276858.P7993978872575975318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.sqrt (8 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276858.P7993978872575975318

namespace A276858

/-- `runs[floor((1+n)/sqrt(8))]` -/
def P7993978872575975318.Spec : Prop :=
  ∀ n, (P7993978872575975318.a n : ℤ) = A276858 (n + 1)

end A276858

/-! ## A276858.P11898475076661064322

`dr(runs[ceil((1+n)/sqrt(8))])`
-/

namespace A276858.P11898475076661064322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)

end

end A276858.P11898475076661064322

namespace A276858

/-- `dr(runs[ceil((1+n)/sqrt(8))])` -/
def P11898475076661064322.Spec : Prop :=
  ∀ n, (P11898475076661064322.a n : ℤ) = A276858 (n + 1)

end A276858

/-! ## A276858.P13308403345671192360

`xor(3, Δ[ceil(n*(3-sqrt(8)))])`
-/

namespace A276858.P13308403345671192360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (3 - Real.sqrt (8 : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (f1 (n + 1) - f1 n)

end

end A276858.P13308403345671192360

namespace A276858

/-- `xor(3, Δ[ceil(n*(3-sqrt(8)))])` -/
def P13308403345671192360.Spec : Prop :=
  ∀ n, P13308403345671192360.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P17119158568513359319

`and(3, runs[ceil((1+n)/sqrt(8))])`
-/

namespace A276858.P17119158568513359319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276858.P17119158568513359319

namespace A276858

/-- `and(3, runs[ceil((1+n)/sqrt(8))])` -/
def P17119158568513359319.Spec : Prop :=
  ∀ n, (P17119158568513359319.a n : ℤ) = A276858 (n + 1)

end A276858

/-! ## A276858.P17882130517304355656

`runs[ceil((1+n)/sqrt(8))]%44`
-/

namespace A276858.P17882130517304355656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) % 44

end

end A276858.P17882130517304355656

namespace A276858

/-- `runs[ceil((1+n)/sqrt(8))]%44` -/
def P17882130517304355656.Spec : Prop :=
  ∀ n, (P17882130517304355656.a n : ℤ) = A276858 (n + 1)

end A276858

/-! ## A276858.P887844783495540677

`row(runs[ceil((1+n)/sqrt(8))])+1`
-/

namespace A276858.P887844783495540677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) + 1

end

end A276858.P887844783495540677

namespace A276858

/-- `row(runs[ceil((1+n)/sqrt(8))])+1` -/
def P887844783495540677.Spec : Prop :=
  ∀ n, (P887844783495540677.a n : ℤ) = A276858 (n + 1)

end A276858

/-! ## A276858.P196982521547886942

`runs[ceil((n+1)/sqrt(8))]+C(n, n+1)`
-/

namespace A276858.P196982521547886942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + Nat.choose n (n + 1)

end

end A276858.P196982521547886942

namespace A276858

/-- `runs[ceil((n+1)/sqrt(8))]+C(n, n+1)` -/
def P196982521547886942.Spec : Prop :=
  ∀ n, (P196982521547886942.a n : ℤ) = A276858 (n + 1)

end A276858

/-! ## A276858.P4876479302285241086

`3-Δ[A195177(n)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276858

/-- `3-Δ[A195177(n)]` -/
def P4876479302285241086.Spec : Prop :=
  ∀ n, P4876479302285241086.a n = A276858 (n + 1)

theorem P4876479302285241086.correct : P4876479302285241086.Spec := by
  intro n
  simp only [A276858, Nat.add_sub_cancel]

end A276858

/-! ## A276858.P333216743857695173

`4-Δ[A195178(n)]`
-/

namespace A276858.P333216743857695173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (f1 (n + 1) - f1 n)

end

end A276858.P333216743857695173

namespace A276858

/-- `4-Δ[A195178(n)]` -/
def P333216743857695173.Spec : Prop :=
  ∀ n, P333216743857695173.a n = A276858 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P333216743857695173.correct : P333216743857695173.Spec := by
  sequence_tactic Tactics.unfold_references [A276858] [A276858.P333216743857695173.f1, A276858.P333216743857695173.a, A276858.P4876479302285241086.f1, A276858.P4876479302285241086.a] [A195177, A195177.P651983526202513123.a, A195178, A195178.P13129221249738795055.a] {features := ["sqrt"]}

end A276858

/-! ## A276858.P3379518149892299811

`5-Δ[A195179(n)]`
-/

namespace A276858.P3379518149892299811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195179 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (f1 (n + 1) - f1 n)

end

end A276858.P3379518149892299811

namespace A276858

/-- `5-Δ[A195179(n)]` -/
def P3379518149892299811.Spec : Prop :=
  ∀ n, P3379518149892299811.a n = A276858 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3379518149892299811.correct : P3379518149892299811.Spec := by
  sequence_tactic Tactics.unfold_references [A276858] [A276858.P3379518149892299811.f1, A276858.P3379518149892299811.a, A276858.P4876479302285241086.f1, A276858.P4876479302285241086.a] [A195177, A195177.P651983526202513123.a, A195179, A195179.P15459766949902108573.a] {features := ["sqrt"]}

end A276858

/-! ## A276858.P5253204504976343780

`A018245(n+1)-2`
-/

namespace A276858.P5253204504976343780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018245 (n + 1) - 2

end

end A276858.P5253204504976343780

namespace A276858

/-- `A018245(n+1)-2` -/
def P5253204504976343780.Spec : Prop :=
  ∀ n, P5253204504976343780.a n = A276858 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5253204504976343780.correct : P5253204504976343780.Spec := by
  sequence_tactic Tactics.unfold_references [A276858] [A276858.P5253204504976343780.a, A276858.P4876479302285241086.f1, A276858.P4876479302285241086.a] [A018245, A018245.P6139162678383067992.f1, A018245.P6139162678383067992.a, A195177, A195177.P651983526202513123.a] {features := ["sqrt"]}

end A276858

/-! ## A276858.P7635368354235280635

`Δ[A245207(n)]-Δ[n²]`
-/

namespace A276858.P7635368354235280635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245207 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A276858.P7635368354235280635

namespace A276858

/-- `Δ[A245207(n)]-Δ[n²]` -/
def P7635368354235280635.Spec : Prop :=
  ∀ n, P7635368354235280635.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P16236446878063564871

`A006530(runs[ceil((n+1)/sqrt(8))])`
-/

namespace A276858.P16236446878063564871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276858.P16236446878063564871

namespace A276858

/-- `A006530(runs[ceil((n+1)/sqrt(8))])` -/
def P16236446878063564871.Spec : Prop :=
  ∀ n, P16236446878063564871.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P12280603092880765957

`A020639(runs[ceil((n+1)/sqrt(8))])`
-/

namespace A276858.P12280603092880765957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (8 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276858.P12280603092880765957

namespace A276858

/-- `A020639(runs[ceil((n+1)/sqrt(8))])` -/
def P12280603092880765957.Spec : Prop :=
  ∀ n, P12280603092880765957.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P10538689002943764063

`A195178(2/Δ[A195178(n)])`
-/

namespace A276858.P10538689002943764063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195178 (SequenceMachineLib.roundAway (2 / (f1 (n + 1) - f1 n : ℚ))).toNat

end

end A276858.P10538689002943764063

namespace A276858

/-- `A195178(2/Δ[A195178(n)])` -/
def P10538689002943764063.Spec : Prop :=
  ∀ n, P10538689002943764063.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P1539847656200813916

`A276864(n+1)+A214848(n)-2`
-/

namespace A276858.P1539847656200813916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276864 (n + 1) + (A214848 n - 2)

end

end A276858.P1539847656200813916

namespace A276858

/-- `A276864(n+1)+A214848(n)-2` -/
def P1539847656200813916.Spec : Prop :=
  ∀ n, P1539847656200813916.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P1972051413915253761

`A008918(n+1)%A018245(n+1)`
-/

namespace A276858.P1972051413915253761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008918 (n + 1)) (A018245 (n + 1))

end

end A276858.P1972051413915253761

namespace A276858

/-- `A008918(n+1)%A018245(n+1)` -/
def P1972051413915253761.Spec : Prop :=
  ∀ n, P1972051413915253761.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P5817661073575088214

`A083812(n+1)%A018245(n+1)`
-/

namespace A276858.P5817661073575088214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083812 (n + 1)) (A018245 (n + 1))

end

end A276858.P5817661073575088214

namespace A276858

/-- `A083812(n+1)%A018245(n+1)` -/
def P5817661073575088214.Spec : Prop :=
  ∀ n, P5817661073575088214.a n = A276858 (n + 1)

end A276858

/-! ## A276858.P12950263438119951273

`A191705(A195179(n+1)-A195179(n))`
-/

namespace A276858.P12950263438119951273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191705 (A195179 (n + 1) - A195179 n).toNat

end

end A276858.P12950263438119951273

namespace A276858

/-- `A191705(A195179(n+1)-A195179(n))` -/
def P12950263438119951273.Spec : Prop :=
  ∀ n, P12950263438119951273.a n = A276858 (n + 1)

end A276858

/-!
# A276859: First differences of the Beatty sequence A022843 for e.

The programs for A276859, the canonical program `A276859.P16064687056217830407` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276859 has offset 1).

The definition of A276859 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276859.P1726358341249127981

`Δ[floor(e*n)]`
-/

namespace A276859.P1726358341249127981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp 1 * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276859.P1726358341249127981

namespace A276859

/-- `Δ[floor(e*n)]` -/
def P1726358341249127981.Spec : Prop :=
  ∀ n, P1726358341249127981.a n = A276859 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1726358341249127981.correct : P1726358341249127981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276859] [A276859.P1726358341249127981.f1, A276859.P1726358341249127981.a, A276859.P16064687056217830407.a] [A022843, A022843.P5357273111751487291.a]

end A276859

/-! ## A276859.P3176810059874056078

`p?[runs[ceil(n/e)]]`
-/

namespace A276859.P3176810059874056078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.exp 1⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A276859.P3176810059874056078

namespace A276859

/-- `p?[runs[ceil(n/e)]]` -/
def P3176810059874056078.Spec : Prop :=
  ∀ n, (P3176810059874056078.a n : ℤ) = A276859 (n + 1)

end A276859

/-! ## A276859.P4944847743629686830

`runs[floor((1+n)/e)]`
-/

namespace A276859.P4944847743629686830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.exp 1⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276859.P4944847743629686830

namespace A276859

/-- `runs[floor((1+n)/e)]` -/
def P4944847743629686830.Spec : Prop :=
  ∀ n, (P4944847743629686830.a n : ℤ) = A276859 (n + 1)

end A276859

/-! ## A276859.P9038162427142656028

`dr(runs[ceil((n+1)/e)])`
-/

namespace A276859.P9038162427142656028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.exp 1⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)

end

end A276859.P9038162427142656028

namespace A276859

/-- `dr(runs[ceil((n+1)/e)])` -/
def P9038162427142656028.Spec : Prop :=
  ∀ n, (P9038162427142656028.a n : ℤ) = A276859 (n + 1)

end A276859

/-! ## A276859.P11629348027128089052

`or(2, runs[ceil((n+1)/e)])`
-/

namespace A276859.P11629348027128089052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.exp 1⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276859.P11629348027128089052

namespace A276859

/-- `or(2, runs[ceil((n+1)/e)])` -/
def P11629348027128089052.Spec : Prop :=
  ∀ n, (P11629348027128089052.a n : ℤ) = A276859 (n + 1)

end A276859

/-! ## A276859.P15662711047431699787

`A005117(runs[ceil((n+1)/e)])`
-/

namespace A276859.P15662711047431699787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.exp 1⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276859.P15662711047431699787

namespace A276859

/-- `A005117(runs[ceil((n+1)/e)])` -/
def P15662711047431699787.Spec : Prop :=
  ∀ n, P15662711047431699787.a n = A276859 (n + 1)

end A276859

/-! ## A276859.P9891488732494451967

`A006530(runs[ceil((n+1)/e)])`
-/

namespace A276859.P9891488732494451967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.exp 1⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276859.P9891488732494451967

namespace A276859

/-- `A006530(runs[ceil((n+1)/e)])` -/
def P9891488732494451967.Spec : Prop :=
  ∀ n, P9891488732494451967.a n = A276859 (n + 1)

end A276859

/-! ## A276859.P7068207683364738151

`A020639(runs[ceil((n+1)/e)])`
-/

namespace A276859.P7068207683364738151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.exp 1⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276859.P7068207683364738151

namespace A276859

/-- `A020639(runs[ceil((n+1)/e)])` -/
def P7068207683364738151.Spec : Prop :=
  ∀ n, P7068207683364738151.a n = A276859 (n + 1)

end A276859

/-! ## A276859.P16064687056217830407

`A022843(n+1)-A022843(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276859

/-- `A022843(n+1)-A022843(n)` -/
def P16064687056217830407.Spec : Prop :=
  ∀ n, P16064687056217830407.a n = A276859 (n + 1)

theorem P16064687056217830407.correct : P16064687056217830407.Spec := by
  intro n
  simp only [A276859, Nat.add_sub_cancel]

end A276859

/-! ## A276859.P1203488861344889310

`runs[fp[floor(e*n)]]`
-/

namespace A276859.P1203488861344889310
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp 1 * (n : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276859.P1203488861344889310

namespace A276859

/-- `runs[fp[floor(e*n)]]` -/
def P1203488861344889310.Spec : Prop :=
  ∀ n, (P1203488861344889310.a n : ℤ) = A276859 (n + 1)

end A276859

/-! ## A276859.P3555598530469097118

`∑{#}[n, C(n, #)*A325734(#+1)]`
-/

namespace A276859.P3555598530469097118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A325734 (k + 1)

end

end A276859.P3555598530469097118

namespace A276859

/-- `∑{#}[n, C(n, #)*A325734(#+1)]` -/
def P3555598530469097118.Spec : Prop :=
  ∀ n, P3555598530469097118.a n = A276859 (n + 1)

end A276859

/-!
# A276860: First differences of the Beatty sequence A276853 for 2*e.

The programs for A276860, the canonical program `A276860.P15539453745138386374` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276860 has offset 1).

The definition of A276860 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276860.P13969715550975831593

`Δ[floor(2*e*n)]`
-/

namespace A276860.P13969715550975831593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.exp 1 * (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276860.P13969715550975831593

namespace A276860

/-- `Δ[floor(2*e*n)]` -/
def P13969715550975831593.Spec : Prop :=
  ∀ n, P13969715550975831593.a n = A276860 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13969715550975831593.correct : P13969715550975831593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276860] [A276860.P13969715550975831593.f1, A276860.P13969715550975831593.a, A276860.P15539453745138386374.a] [A276853, A276853.P13809500962673387750.a]

end A276860

/-! ## A276860.P17484075350758704434

`char[comp[A327211(n)+n]]+5`
-/

namespace A276860.P17484075350758704434
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327211 n + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + 5

end

end A276860.P17484075350758704434

namespace A276860

/-- `char[comp[A327211(n)+n]]+5` -/
def P17484075350758704434.Spec : Prop :=
  ∀ n, (P17484075350758704434.a n : ℤ) = A276860 (n + 1)

end A276860

/-! ## A276860.P15539453745138386374

`A276853(n+1)-A276853(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276860

/-- `A276853(n+1)-A276853(n)` -/
def P15539453745138386374.Spec : Prop :=
  ∀ n, P15539453745138386374.a n = A276860 (n + 1)

theorem P15539453745138386374.correct : P15539453745138386374.Spec := by
  intro n
  simp only [A276860, Nat.add_sub_cancel]

end A276860

/-! ## A276860.P12562376923011706952

`6-Δ[A195182(n)]`
-/

namespace A276860.P12562376923011706952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195182 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - (f1 (n + 1) - f1 n)

end

end A276860.P12562376923011706952

namespace A276860

/-- `6-Δ[A195182(n)]` -/
def P12562376923011706952.Spec : Prop :=
  ∀ n, P12562376923011706952.a n = A276860 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12562376923011706952.correct : P12562376923011706952.Spec := by
  sequence_tactic Tactics.unfold_references [A276860] [A276860.P12562376923011706952.f1, A276860.P12562376923011706952.a, A276860.P15539453745138386374.a] [A195182, A195182.P2082398744835701677.a, A276853, A276853.P13809500962673387750.a] {features := []}

end A276860

/-! ## A276860.P3307127924229346207

`A194375(A195182(n)+5-A195182(n+1))`
-/

namespace A276860.P3307127924229346207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194375 (A195182 n + (5 - A195182 (n + 1))).toNat

end

end A276860.P3307127924229346207

namespace A276860

/-- `A194375(A195182(n)+5-A195182(n+1))` -/
def P3307127924229346207.Spec : Prop :=
  ∀ n, P3307127924229346207.a n = A276860 (n + 1)

end A276860

/-! ## A276860.P2222892407706355413

`A329839(A195182(n)+5-A195182(n+1))`
-/

namespace A276860.P2222892407706355413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329839 (A195182 n + (5 - A195182 (n + 1))).toNat

end

end A276860.P2222892407706355413

namespace A276860

/-- `A329839(A195182(n)+5-A195182(n+1))` -/
def P2222892407706355413.Spec : Prop :=
  ∀ n, P2222892407706355413.a n = A276860 (n + 1)

end A276860

/-! ## A276860.P17199183835049841867

`A022843(2*(n+1))-A022843(2*n)`
-/

namespace A276860.P17199183835049841867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (2 * (n + 1)) - A022843 (2 * n)

end

end A276860.P17199183835049841867

namespace A276860

/-- `A022843(2*(n+1))-A022843(2*n)` -/
def P17199183835049841867.Spec : Prop :=
  ∀ n, P17199183835049841867.a n = A276860 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17199183835049841867.correct : P17199183835049841867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276860] [A276860.P17199183835049841867.a, A276860.P15539453745138386374.a] [A022843, A022843.P5357273111751487291.a, A276853, A276853.P13809500962673387750.a]

end A276860

/-! ## A276860.P18343030412288836171

`A276859(2*n+1)+A276859(2*(n+1))`
-/

namespace A276860.P18343030412288836171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276859 (2 * n + 1) + A276859 (2 * (n + 1))

end

end A276860.P18343030412288836171

namespace A276860

/-- `A276859(2*n+1)+A276859(2*(n+1))` -/
def P18343030412288836171.Spec : Prop :=
  ∀ n, P18343030412288836171.a n = A276860 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18343030412288836171.correct : P18343030412288836171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276860] [A276860.P18343030412288836171.a, A276860.P15539453745138386374.a] [A276853, A276853.P13809500962673387750.a, A276859, A276859.P16064687056217830407.a, A022843, A022843.P5357273111751487291.a]

end A276860

/-! ## A276860.P16172165112367476878

`∑{#}[n, C(n, #)*A325736(#+1)]`
-/

namespace A276860.P16172165112367476878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A325736 (k + 1)

end

end A276860.P16172165112367476878

namespace A276860

/-- `∑{#}[n, C(n, #)*A325736(#+1)]` -/
def P16172165112367476878.Spec : Prop :=
  ∀ n, P16172165112367476878.a n = A276860 (n + 1)

end A276860

/-!
# A276861: First differences of the Beatty sequence A038130 for 2*Pi.

The programs for A276861, the canonical program `A276861.P8318770617900209663` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276861 has offset 1).

The definition of A276861 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276861.P8318770617900209663

`Δ[floor(2*π*n)]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276861

/-- `Δ[floor(2*π*n)]` -/
def P8318770617900209663.Spec : Prop :=
  ∀ n, P8318770617900209663.a n = A276861 (n + 1)

theorem P8318770617900209663.correct : P8318770617900209663.Spec := by
  intro n
  simp only [A276861, Nat.add_sub_cancel]

end A276861

/-!
# A276862: First differences of the Beatty sequence A003151 for 1 + sqrt(2).

The programs for A276862, the canonical program `A276862.P8562040950423449081` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276862 has offset 1).

The definition of A276862 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276862.P8562040950423449081

`floor((n+2)*(1+sqrt(2)))-floor((n+1)*(1+sqrt(2)))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276862

/-- `floor((n+2)*(1+sqrt(2)))-floor((n+1)*(1+sqrt(2)))` -/
def P8562040950423449081.Spec : Prop :=
  ∀ n, P8562040950423449081.a n = A276862 (n + 1)

theorem P8562040950423449081.correct : P8562040950423449081.Spec := by
  intro n
  simp only [A276862, Nat.add_sub_cancel]

end A276862

/-! ## A276862.P12098402433192880299

`11%Δ[comp[floor(n*sqrt(2))]]`
-/

namespace A276862.P12098402433192880299
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 11 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A276862.P12098402433192880299

namespace A276862

/-- `11%Δ[comp[floor(n*sqrt(2))]]` -/
def P12098402433192880299.Spec : Prop :=
  ∀ n, P12098402433192880299.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P9444690799464059220

`runs[floor((2+n)/sqrt(2))]+1`
-/

namespace A276862.P9444690799464059220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 1

end

end A276862.P9444690799464059220

namespace A276862

/-- `runs[floor((2+n)/sqrt(2))]+1` -/
def P9444690799464059220.Spec : Prop :=
  ∀ n, (P9444690799464059220.a n : ℤ) = A276862 (n + 1)

end A276862

/-! ## A276862.P3194029201368772273

`runs[floor((n+3)*sqrt(2))-n]`
-/

namespace A276862.P3194029201368772273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℝ) * Real.sqrt (2 : ℝ)⌋ - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276862.P3194029201368772273

namespace A276862

/-- `runs[floor((n+3)*sqrt(2))-n]` -/
def P3194029201368772273.Spec : Prop :=
  ∀ n, (P3194029201368772273.a n : ℤ) = A276862 (n + 1)

end A276862

/-! ## A276862.P9310457095123926100

`Δ[ceil((n+1)*sqrt(2))]!+1`
-/

namespace A276862.P9310457095123926100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f1 (n + 1) - f1 n).toNat + 1

end

end A276862.P9310457095123926100

namespace A276862

/-- `Δ[ceil((n+1)*sqrt(2))]!+1` -/
def P9310457095123926100.Spec : Prop :=
  ∀ n, (P9310457095123926100.a n : ℤ) = A276862 (n + 1)

end A276862

/-! ## A276862.P16604366366529734565

`dr(Δ[floor((n+1)*sqrt(2))])+1`
-/

namespace A276862.P16604366366529734565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n) + 1

end

end A276862.P16604366366529734565

namespace A276862

/-- `dr(Δ[floor((n+1)*sqrt(2))])+1` -/
def P16604366366529734565.Spec : Prop :=
  ∀ n, (P16604366366529734565.a n : ℤ) = A276862 (n + 1)

end A276862

/-! ## A276862.P7461926333660697902

`dr(Δ[ceil((sqrt(2)+1)*(n+1))])`
-/

namespace A276862.P7461926333660697902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (2 : ℝ) + 1) * (n + 1 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A276862.P7461926333660697902

namespace A276862

/-- `dr(Δ[ceil((sqrt(2)+1)*(n+1))])` -/
def P7461926333660697902.Spec : Prop :=
  ∀ n, (P7461926333660697902.a n : ℤ) = A276862 (n + 1)

end A276862

/-! ## A276862.P4650264836723003211

`1-Δ[floor(xor(n, -1)*sqrt(2))]`
-/

namespace A276862.P4650264836723003211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.xor (n : ℤ) (-1) : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A276862.P4650264836723003211

namespace A276862

/-- `1-Δ[floor(xor(n, -1)*sqrt(2))]` -/
def P4650264836723003211.Spec : Prop :=
  ∀ n, P4650264836723003211.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P12575881900452081251

`Δ[floor((n+1)*sqrt(2))]%3+1`
-/

namespace A276862.P12575881900452081251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 3 + 1

end

end A276862.P12575881900452081251

namespace A276862

/-- `Δ[floor((n+1)*sqrt(2))]%3+1` -/
def P12575881900452081251.Spec : Prop :=
  ∀ n, P12575881900452081251.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P4008962453153340320

`gcd(2, Δ[ceil((n+1)*sqrt(2))])+1`
-/

namespace A276862.P4008962453153340320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (f1 (n + 1) - f1 n) + 1

end

end A276862.P4008962453153340320

namespace A276862

/-- `gcd(2, Δ[ceil((n+1)*sqrt(2))])+1` -/
def P4008962453153340320.Spec : Prop :=
  ∀ n, (P4008962453153340320.a n : ℤ) = A276862 (n + 1)

end A276862

/-! ## A276862.P3101695232788060103

`and(3, Δ[floor((n+1)*(1+sqrt(2)))])`
-/

namespace A276862.P3101695232788060103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * (1 + Real.sqrt (2 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (f1 (n + 1) - f1 n)

end

end A276862.P3101695232788060103

namespace A276862

/-- `and(3, Δ[floor((n+1)*(1+sqrt(2)))])` -/
def P3101695232788060103.Spec : Prop :=
  ∀ n, P3101695232788060103.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P4136127995289903053

`or(2, Δ[ceil((n+1)/(sqrt(2)+1))])`
-/

namespace A276862.P4136127995289903053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / (Real.sqrt (2 : ℝ) + 1)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (n + 1) - f1 n)

end

end A276862.P4136127995289903053

namespace A276862

/-- `or(2, Δ[ceil((n+1)/(sqrt(2)+1))])` -/
def P4136127995289903053.Spec : Prop :=
  ∀ n, P4136127995289903053.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P5710152659383464421

`xor(2, Δ[ceil((n+1)/(sqrt(2)+1))])`
-/

namespace A276862.P5710152659383464421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / (Real.sqrt (2 : ℝ) + 1)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (f1 (n + 1) - f1 n)

end

end A276862.P5710152659383464421

namespace A276862

/-- `xor(2, Δ[ceil((n+1)/(sqrt(2)+1))])` -/
def P5710152659383464421.Spec : Prop :=
  ∀ n, P5710152659383464421.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P12177747954189929967

`A097509(n+1)`
-/

namespace A276862.P12177747954189929967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097509 (n + 1)

end

end A276862.P12177747954189929967

namespace A276862

/-- `A097509(n+1)` -/
def P12177747954189929967.Spec : Prop :=
  ∀ n, P12177747954189929967.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P1199911961247770770

`A000040(Δ[floor((n+1)*sqrt(2))])`
-/

namespace A276862.P1199911961247770770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (n + 1) - f1 n).toNat

end

end A276862.P1199911961247770770

namespace A276862

/-- `A000040(Δ[floor((n+1)*sqrt(2))])` -/
def P1199911961247770770.Spec : Prop :=
  ∀ n, P1199911961247770770.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P12510542855131873450

`A000041(Δ[ceil((sqrt(2)+1)*(n+1))])`
-/

namespace A276862.P12510542855131873450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (2 : ℝ) + 1) * (n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f1 (n + 1) - f1 n).toNat

end

end A276862.P12510542855131873450

namespace A276862

/-- `A000041(Δ[ceil((sqrt(2)+1)*(n+1))])` -/
def P12510542855131873450.Spec : Prop :=
  ∀ n, P12510542855131873450.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P8499859476158410374

`A006530(Δ[ceil((sqrt(2)+1)*(n+1))])`
-/

namespace A276862.P8499859476158410374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (2 : ℝ) + 1) * (n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f1 (n + 1) - f1 n).toNat

end

end A276862.P8499859476158410374

namespace A276862

/-- `A006530(Δ[ceil((sqrt(2)+1)*(n+1))])` -/
def P8499859476158410374.Spec : Prop :=
  ∀ n, P8499859476158410374.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P12706390683307500548

`A010693(A352427(n+1))`
-/

namespace A276862.P12706390683307500548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 (A352427 (n + 1)).toNat

end

end A276862.P12706390683307500548

namespace A276862

/-- `A010693(A352427(n+1))` -/
def P12706390683307500548.Spec : Prop :=
  ∀ n, P12706390683307500548.a n = A276862 (n + 1)

end A276862

/-! ## A276862.P1455876651885503323

`Δ[A003151(n+1)]`
-/

namespace A276862.P1455876651885503323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276862.P1455876651885503323

namespace A276862

/-- `Δ[A003151(n+1)]` -/
def P1455876651885503323.Spec : Prop :=
  ∀ n, P1455876651885503323.a n = A276862 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1455876651885503323.correct : P1455876651885503323.Spec := by
  sequence_tactic Tactics.unfold_references [A276862] [A276862.P1455876651885503323.f1, A276862.P1455876651885503323.a, A276862.P8562040950423449081.a] [A003151, A003151.P5230567170801236160.a] {features := ["sqrt"]}

end A276862

/-! ## A276862.P5864804510535994753

`Δ[A080754(n+1)]`
-/

namespace A276862.P5864804510535994753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276862.P5864804510535994753

namespace A276862

/-- `Δ[A080754(n+1)]` -/
def P5864804510535994753.Spec : Prop :=
  ∀ n, P5864804510535994753.a n = A276862 (n + 1)

end A276862

/-!
# A276863: First differences of the Beatty sequence A276854 for 1 + sqrt(5).

The programs for A276863, the canonical program `A276863.P5985261516785406471` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276863 has offset 1).

The definition of A276863 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276863.P5985261516785406471

`1+floor((n+1)*sqrt(5))-floor(n*sqrt(5))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276863

/-- `1+floor((n+1)*sqrt(5))-floor(n*sqrt(5))` -/
def P5985261516785406471.Spec : Prop :=
  ∀ n, P5985261516785406471.a n = A276863 (n + 1)

theorem P5985261516785406471.correct : P5985261516785406471.Spec := by
  intro n
  simp only [A276863, Nat.add_sub_cancel]

end A276863

/-! ## A276863.P16790777106472362506

`dr(Δ[floor(2*ϕ*n)])`
-/

namespace A276863.P16790777106472362506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A276863.P16790777106472362506

namespace A276863

/-- `dr(Δ[floor(2*ϕ*n)])` -/
def P16790777106472362506.Spec : Prop :=
  ∀ n, (P16790777106472362506.a n : ℤ) = A276863 (n + 1)

end A276863

/-! ## A276863.P6542666990142897409

`∑{d}[Δ[floor(n*sqrt(5))], #]`
-/

namespace A276863.P6542666990142897409
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A276863.P6542666990142897409

namespace A276863

/-- `∑{d}[Δ[floor(n*sqrt(5))], #]` -/
def P6542666990142897409.Spec : Prop :=
  ∀ n, (P6542666990142897409.a n : ℤ) = A276863 (n + 1)

end A276863

/-! ## A276863.P13637527545280159897

`Δ[floor(2*ϕ*n)]%5`
-/

namespace A276863.P13637527545280159897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 5

end

end A276863.P13637527545280159897

namespace A276863

/-- `Δ[floor(2*ϕ*n)]%5` -/
def P13637527545280159897.Spec : Prop :=
  ∀ n, P13637527545280159897.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P4433363511001466744

`and(7, Δ[floor(2*ϕ*n)])`
-/

namespace A276863.P4433363511001466744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (f1 (n + 1) - f1 n)

end

end A276863.P4433363511001466744

namespace A276863

/-- `and(7, Δ[floor(2*ϕ*n)])` -/
def P4433363511001466744.Spec : Prop :=
  ∀ n, P4433363511001466744.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P10938919408078799616

`dr(Δ[floor(n*sqrt(5))])+1`
-/

namespace A276863.P10938919408078799616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n) + 1

end

end A276863.P10938919408078799616

namespace A276863

/-- `dr(Δ[floor(n*sqrt(5))])+1` -/
def P10938919408078799616.Spec : Prop :=
  ∀ n, (P10938919408078799616.a n : ℤ) = A276863 (n + 1)

end A276863

/-! ## A276863.P5838728935223489019

`runs[floor((n+1)/(2*ϕ))]`
-/

namespace A276863.P5838728935223489019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / (2 * Real.goldenRatio)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276863.P5838728935223489019

namespace A276863

/-- `runs[floor((n+1)/(2*ϕ))]` -/
def P5838728935223489019.Spec : Prop :=
  ∀ n, (P5838728935223489019.a n : ℤ) = A276863 (n + 1)

end A276863

/-! ## A276863.P9357608368380789708

`Δ[floor(n*sqrt(5))]%2+3`
-/

namespace A276863.P9357608368380789708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2 + 3

end

end A276863.P9357608368380789708

namespace A276863

/-- `Δ[floor(n*sqrt(5))]%2+3` -/
def P9357608368380789708.Spec : Prop :=
  ∀ n, P9357608368380789708.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P18295496803739495830

`Δ[A276854(n)]`
-/

namespace A276863.P18295496803739495830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276863.P18295496803739495830

namespace A276863

/-- `Δ[A276854(n)]` -/
def P18295496803739495830.Spec : Prop :=
  ∀ n, P18295496803739495830.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P10130477945197128296

`A000032(Δ[floor(n*sqrt(5))])`
-/

namespace A276863.P10130477945197128296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f1 (n + 1) - f1 n).toNat

end

end A276863.P10130477945197128296

namespace A276863

/-- `A000032(Δ[floor(n*sqrt(5))])` -/
def P10130477945197128296.Spec : Prop :=
  ∀ n, P10130477945197128296.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P5353212589812897678

`A000203(Δ[floor(n*sqrt(5))])`
-/

namespace A276863.P5353212589812897678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (f1 (n + 1) - f1 n).toNat

end

end A276863.P5353212589812897678

namespace A276863

/-- `A000203(Δ[floor(n*sqrt(5))])` -/
def P5353212589812897678.Spec : Prop :=
  ∀ n, P5353212589812897678.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P8722436233255566850

`A000720(2*(Δ[floor(n*sqrt(5))]+1))`
-/

namespace A276863.P8722436233255566850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (2 * (f1 (n + 1) - f1 n + 1)).toNat

end

end A276863.P8722436233255566850

namespace A276863

/-- `A000720(2*(Δ[floor(n*sqrt(5))]+1))` -/
def P8722436233255566850.Spec : Prop :=
  ∀ n, P8722436233255566850.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P2625858085715873563

`Δ[A026351(2*n)]`
-/

namespace A276863.P2625858085715873563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276863.P2625858085715873563

namespace A276863

/-- `Δ[A026351(2*n)]` -/
def P2625858085715873563.Spec : Prop :=
  ∀ n, P2625858085715873563.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P16042833508534480882

`Δ[A066096(2*n)]`
-/

namespace A276863.P16042833508534480882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066096 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276863.P16042833508534480882

namespace A276863

/-- `Δ[A066096(2*n)]` -/
def P16042833508534480882.Spec : Prop :=
  ∀ n, P16042833508534480882.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P6167864761495727240

`min(A276867(2*n+1), A276867(2*(n+1)))`
-/

namespace A276863.P6167864761495727240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A276867 (2 * n + 1)) (A276867 (2 * (n + 1)))

end

end A276863.P6167864761495727240

namespace A276863

/-- `min(A276867(2*n+1), A276867(2*(n+1)))` -/
def P6167864761495727240.Spec : Prop :=
  ∀ n, P6167864761495727240.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P15336530620605823753

`Δ[A026355(2*n+1)]`
-/

namespace A276863.P15336530620605823753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026355 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276863.P15336530620605823753

namespace A276863

/-- `Δ[A026355(2*n+1)]` -/
def P15336530620605823753.Spec : Prop :=
  ∀ n, P15336530620605823753.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P10943219132473747898

`Δ[A099267(2*n+1)]`
-/

namespace A276863.P10943219132473747898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099267 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276863.P10943219132473747898

namespace A276863

/-- `Δ[A099267(2*n+1)]` -/
def P10943219132473747898.Spec : Prop :=
  ∀ n, P10943219132473747898.a n = A276863 (n + 1)

end A276863

/-! ## A276863.P6596186979998107405

`A110006(A276854(n+1))`
-/

namespace A276863.P6596186979998107405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110006 (A276854 (n + 1)).toNat

end

end A276863.P6596186979998107405

namespace A276863

/-- `A110006(A276854(n+1))` -/
def P6596186979998107405.Spec : Prop :=
  ∀ n, P6596186979998107405.a n = A276863 (n + 1)

end A276863

/-!
# A276864: First differences of the Beatty sequence A001952 for 2 + sqrt(2).

The programs for A276864, the canonical program `A276864.P7070508175847101168` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276864 has offset 1).

The definition of A276864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276864.P7070508175847101168

`2+floor((n+1)*sqrt(2))-floor(n*sqrt(2))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276864

/-- `2+floor((n+1)*sqrt(2))-floor(n*sqrt(2))` -/
def P7070508175847101168.Spec : Prop :=
  ∀ n, P7070508175847101168.a n = A276864 (n + 1)

theorem P7070508175847101168.correct : P7070508175847101168.Spec := by
  intro n
  simp only [A276864, Nat.add_sub_cancel]

end A276864

/-! ## A276864.P9068976719405957858

`Δ[floor(n*sqrt(2))]!+2`
-/

namespace A276864.P9068976719405957858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f1 (n + 1) - f1 n).toNat + 2

end

end A276864.P9068976719405957858

namespace A276864

/-- `Δ[floor(n*sqrt(2))]!+2` -/
def P9068976719405957858.Spec : Prop :=
  ∀ n, (P9068976719405957858.a n : ℤ) = A276864 (n + 1)

end A276864

/-! ## A276864.P9393666404510207749

`dr(Δ[floor((sqrt(2)+2)*n)])`
-/

namespace A276864.P9393666404510207749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (2 : ℝ) + 2) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A276864.P9393666404510207749

namespace A276864

/-- `dr(Δ[floor((sqrt(2)+2)*n)])` -/
def P9393666404510207749.Spec : Prop :=
  ∀ n, (P9393666404510207749.a n : ℤ) = A276864 (n + 1)

end A276864

/-! ## A276864.P16404000296583897785

`Δ[comp[ceil(sqrt(2)*n)]]%8`
-/

namespace A276864.P16404000296583897785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 : ℝ) * (n : ℝ)⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) 8

end

end A276864.P16404000296583897785

namespace A276864

/-- `Δ[comp[ceil(sqrt(2)*n)]]%8` -/
def P16404000296583897785.Spec : Prop :=
  ∀ n, P16404000296583897785.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P6733819139830691004

`3%Δ[floor(n*sqrt(2))]+3`
-/

namespace A276864.P6733819139830691004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f1 (n + 1) - f1 n) + 3

end

end A276864.P6733819139830691004

namespace A276864

/-- `3%Δ[floor(n*sqrt(2))]+3` -/
def P6733819139830691004.Spec : Prop :=
  ∀ n, P6733819139830691004.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P6795658575875654335

`and(7, Δ[floor(sqrt(2)*n)])+2`
-/

namespace A276864.P6795658575875654335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (f1 (n + 1) - f1 n) + 2

end

end A276864.P6795658575875654335

namespace A276864

/-- `and(7, Δ[floor(sqrt(2)*n)])+2` -/
def P6795658575875654335.Spec : Prop :=
  ∀ n, P6795658575875654335.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P5977638332608801730

`gcd(24, 2+Δ[floor(n*sqrt(2))])`
-/

namespace A276864.P5977638332608801730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 24 (2 + (f1 (n + 1) - f1 n))

end

end A276864.P5977638332608801730

namespace A276864

/-- `gcd(24, 2+Δ[floor(n*sqrt(2))])` -/
def P5977638332608801730.Spec : Prop :=
  ∀ n, (P5977638332608801730.a n : ℤ) = A276864 (n + 1)

end A276864

/-! ## A276864.P8000473922210922275

`runs[floor((1+n)/sqrt(2))]+2`
-/

namespace A276864.P8000473922210922275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 2

end

end A276864.P8000473922210922275

namespace A276864

/-- `runs[floor((1+n)/sqrt(2))]+2` -/
def P8000473922210922275.Spec : Prop :=
  ∀ n, (P8000473922210922275.a n : ℤ) = A276864 (n + 1)

end A276864

/-! ## A276864.P4904957219249778323

`5-2/Δ[floor(sqrt(2)*n)]!`
-/

namespace A276864.P4904957219249778323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 - 2 / (Nat.factorial (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A276864.P4904957219249778323

namespace A276864

/-- `5-2/Δ[floor(sqrt(2)*n)]!` -/
def P4904957219249778323.Spec : Prop :=
  ∀ n, P4904957219249778323.a n = (A276864 (n + 1) : ℚ)

end A276864

/-! ## A276864.P6530243646865529714

`C(Δ[floor(n*sqrt(2))], 2)²+3`
-/

namespace A276864.P6530243646865529714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2 ^ 2 + 3

end

end A276864.P6530243646865529714

namespace A276864

/-- `C(Δ[floor(n*sqrt(2))], 2)²+3` -/
def P6530243646865529714.Spec : Prop :=
  ∀ n, (P6530243646865529714.a n : ℤ) = A276864 (n + 1)

end A276864

/-! ## A276864.P1623185921905064002

`row(3*Δ[floor(sqrt(2)*n)])+1`
-/

namespace A276864.P1623185921905064002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (3 * (f1 (n + 1) - f1 n)).toNat + 1

end

end A276864.P1623185921905064002

namespace A276864

/-- `row(3*Δ[floor(sqrt(2)*n)])+1` -/
def P1623185921905064002.Spec : Prop :=
  ∀ n, (P1623185921905064002.a n : ℤ) = A276864 (n + 1)

end A276864

/-! ## A276864.P6668022310979592685

`A040249(Δ[floor(n*sqrt(2))])`
-/

namespace A276864.P6668022310979592685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040249 (f1 (n + 1) - f1 n).toNat

end

end A276864.P6668022310979592685

namespace A276864

/-- `A040249(Δ[floor(n*sqrt(2))])` -/
def P6668022310979592685.Spec : Prop :=
  ∀ n, P6668022310979592685.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P15240380588258675467

`A127804(Δ[floor(n*sqrt(2))])`
-/

namespace A276864.P15240380588258675467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127804 (f1 (n + 1) - f1 n).toNat

end

end A276864.P15240380588258675467

namespace A276864

/-- `A127804(Δ[floor(n*sqrt(2))])` -/
def P15240380588258675467.Spec : Prop :=
  ∀ n, P15240380588258675467.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P17591421615195406068

`A195019(Δ[floor(n*sqrt(2))])`
-/

namespace A276864.P17591421615195406068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195019 (f1 (n + 1) - f1 n).toNat

end

end A276864.P17591421615195406068

namespace A276864

/-- `A195019(Δ[floor(n*sqrt(2))])` -/
def P17591421615195406068.Spec : Prop :=
  ∀ n, P17591421615195406068.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P13183153129961454924

`A000032(runs[ceil((n+1)/(sqrt(2)+1))])`
-/

namespace A276864.P13183153129961454924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / (Real.sqrt (2 : ℝ) + 1)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276864.P13183153129961454924

namespace A276864

/-- `A000032(runs[ceil((n+1)/(sqrt(2)+1))])` -/
def P13183153129961454924.Spec : Prop :=
  ∀ n, P13183153129961454924.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P10384538503077550858

`A000203(runs[ceil((n+1)/(sqrt(2)+1))])`
-/

namespace A276864.P10384538503077550858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / (Real.sqrt (2 : ℝ) + 1)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A276864.P10384538503077550858

namespace A276864

/-- `A000203(runs[ceil((n+1)/(sqrt(2)+1))])` -/
def P10384538503077550858.Spec : Prop :=
  ∀ n, P10384538503077550858.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P6369858129482787239

`A182691(Δ[A001951(n)])`
-/

namespace A276864.P6369858129482787239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182691 (f1 (n + 1) - f1 n).toNat

end

end A276864.P6369858129482787239

namespace A276864

/-- `A182691(Δ[A001951(n)])` -/
def P6369858129482787239.Spec : Prop :=
  ∀ n, P6369858129482787239.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P6760409344718069794

`A189080(Δ[A001951(n)])`
-/

namespace A276864.P6760409344718069794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189080 (f1 (n + 1) - f1 n).toNat

end

end A276864.P6760409344718069794

namespace A276864

/-- `A189080(Δ[A001951(n)])` -/
def P6760409344718069794.Spec : Prop :=
  ∀ n, P6760409344718069794.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P16644114669488477156

`A286904(Δ[A001951(n)])`
-/

namespace A276864.P16644114669488477156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286904 (f1 (n + 1) - f1 n).toNat

end

end A276864.P16644114669488477156

namespace A276864

/-- `A286904(Δ[A001951(n)])` -/
def P16644114669488477156.Spec : Prop :=
  ∀ n, P16644114669488477156.a n = A276864 (n + 1)

end A276864

/-! ## A276864.P13962631411333542147

`A395253(A001951(n+1)-A001951(n))`
-/

namespace A276864.P13962631411333542147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395253 (A001951 (n + 1) - A001951 n).toNat

end

end A276864.P13962631411333542147

namespace A276864

/-- `A395253(A001951(n+1)-A001951(n))` -/
def P13962631411333542147.Spec : Prop :=
  ∀ n, P13962631411333542147.a n = A276864 (n + 1)

end A276864

/-!
# A276865: First differences of the Beatty sequence A003512 for 2 + sqrt(3).

The programs for A276865, the canonical program `A276865.P9846048021938622191` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276865 has offset 1).

The definition of A276865 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276865.P9846048021938622191

`2+Δ[floor(sqrt(3)*n)]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276865

/-- `2+Δ[floor(sqrt(3)*n)]` -/
def P9846048021938622191.Spec : Prop :=
  ∀ n, P9846048021938622191.a n = A276865 (n + 1)

theorem P9846048021938622191.correct : P9846048021938622191.Spec := by
  intro n
  simp only [A276865, Nat.add_sub_cancel]

end A276865

/-! ## A276865.P11379195573127462138

`runs[floor((n+1)/(sqrt(3)+2))]`
-/

namespace A276865.P11379195573127462138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / (Real.sqrt (3 : ℝ) + 2)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276865.P11379195573127462138

namespace A276865

/-- `runs[floor((n+1)/(sqrt(3)+2))]` -/
def P11379195573127462138.Spec : Prop :=
  ∀ n, (P11379195573127462138.a n : ℤ) = A276865 (n + 1)

end A276865

/-! ## A276865.P11060663879538828084

`Δ[comp[ceil(n/(sqrt(3)-1))]]%5`
-/

namespace A276865.P11060663879538828084
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / (Real.sqrt (3 : ℝ) - 1)⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) 5

end

end A276865.P11060663879538828084

namespace A276865

/-- `Δ[comp[ceil(n/(sqrt(3)-1))]]%5` -/
def P11060663879538828084.Spec : Prop :=
  ∀ n, P11060663879538828084.a n = A276865 (n + 1)

end A276865

/-! ## A276865.P9287617196522560464

`Δ[A188069(n+1)]`
-/

namespace A276865.P9287617196522560464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276865.P9287617196522560464

namespace A276865

/-- `Δ[A188069(n+1)]` -/
def P9287617196522560464.Spec : Prop :=
  ∀ n, P9287617196522560464.a n = A276865 (n + 1)

end A276865

/-! ## A276865.P7950920132452008550

`Δ[A188072(Δ[n²])]`
-/

namespace A276865.P7950920132452008550
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276865.P7950920132452008550

namespace A276865

/-- `Δ[A188072(Δ[n²])]` -/
def P7950920132452008550.Spec : Prop :=
  ∀ n, P7950920132452008550.a n = A276865 (n + 1)

end A276865

/-! ## A276865.P9787561847573047884

`Δ[fp[A195120(n)]]`
-/

namespace A276865.P9787561847573047884
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A276865.P9787561847573047884

namespace A276865

/-- `Δ[fp[A195120(n)]]` -/
def P9787561847573047884.Spec : Prop :=
  ∀ n, P9787561847573047884.a n = A276865 (n + 1)

end A276865

/-! ## A276865.P8910656105957555347

`A090739(A188068(n+1)+A091113(n+1))`
-/

namespace A276865.P8910656105957555347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090739 (A188068 (n + 1) + A091113 (n + 1)).toNat

end

end A276865.P8910656105957555347

namespace A276865

/-- `A090739(A188068(n+1)+A091113(n+1))` -/
def P8910656105957555347.Spec : Prop :=
  ∀ n, P8910656105957555347.a n = A276865 (n + 1)

end A276865

/-!
# A276866: First differences of the Beatty sequence A004976 for 2 + sqrt(5).

The programs for A276866, the canonical program `A276866.P1138749720515213800` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276866 has offset 1).

The definition of A276866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276866.P17746672199669496406

`Δ[floor(ϕ^3*n)]`
-/

namespace A276866.P17746672199669496406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio ^ 3 * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276866.P17746672199669496406

namespace A276866

/-- `Δ[floor(ϕ^3*n)]` -/
def P17746672199669496406.Spec : Prop :=
  ∀ n, P17746672199669496406.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P13915246566325548070

`xor(6, Δ[floor(n*sqrt(5))])`
-/

namespace A276866.P13915246566325548070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (f1 (n + 1) - f1 n)

end

end A276866.P13915246566325548070

namespace A276866

/-- `xor(6, Δ[floor(n*sqrt(5))])` -/
def P13915246566325548070.Spec : Prop :=
  ∀ n, P13915246566325548070.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P9666334327138993535

`or(4, Δ[floor(n/ϕ^3)])`
-/

namespace A276866.P9666334327138993535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio ^ 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (f1 (n + 1) - f1 n)

end

end A276866.P9666334327138993535

namespace A276866

/-- `or(4, Δ[floor(n/ϕ^3)])` -/
def P9666334327138993535.Spec : Prop :=
  ∀ n, P9666334327138993535.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P8691403606948961127

`dr(Δ[floor((sqrt(5)+2)*n)])`
-/

namespace A276866.P8691403606948961127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (5 : ℝ) + 2) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A276866.P8691403606948961127

namespace A276866

/-- `dr(Δ[floor((sqrt(5)+2)*n)])` -/
def P8691403606948961127.Spec : Prop :=
  ∀ n, (P8691403606948961127.a n : ℤ) = A276866 (n + 1)

end A276866

/-! ## A276866.P3071083644547569338

`runs[floor((n+1)/ϕ^3)]`
-/

namespace A276866.P3071083644547569338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio ^ 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276866.P3071083644547569338

namespace A276866

/-- `runs[floor((n+1)/ϕ^3)]` -/
def P3071083644547569338.Spec : Prop :=
  ∀ n, (P3071083644547569338.a n : ℤ) = A276866 (n + 1)

end A276866

/-! ## A276866.P6371339497505940771

`runs[ceil((n+1)/sqrt(5))]+2`
-/

namespace A276866.P6371339497505940771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (5 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 2

end

end A276866.P6371339497505940771

namespace A276866

/-- `runs[ceil((n+1)/sqrt(5))]+2` -/
def P6371339497505940771.Spec : Prop :=
  ∀ n, (P6371339497505940771.a n : ℤ) = A276866 (n + 1)

end A276866

/-! ## A276866.P8381697390963459319

`Δ[floor(2*n/ϕ)]!+3`
-/

namespace A276866.P8381697390963459319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((n : ℝ) / Real.goldenRatio)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f1 (n + 1) - f1 n).toNat + 3

end

end A276866.P8381697390963459319

namespace A276866

/-- `Δ[floor(2*n/ϕ)]!+3` -/
def P8381697390963459319.Spec : Prop :=
  ∀ n, (P8381697390963459319.a n : ℤ) = A276866 (n + 1)

end A276866

/-! ## A276866.P4043466878617676551

`Δ[floor(ϕ*lcm(2, 2*n))]+1`
-/

namespace A276866.P4043466878617676551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (Nat.lcm 2 (2 * n) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A276866.P4043466878617676551

namespace A276866

/-- `Δ[floor(ϕ*lcm(2, 2*n))]+1` -/
def P4043466878617676551.Spec : Prop :=
  ∀ n, P4043466878617676551.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P10934566705639752458

`Δ[floor(ϕ*2*n)]+gcd(n, n+1)`
-/

namespace A276866.P10934566705639752458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (2 * n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.gcd n (n + 1) : ℤ)

end

end A276866.P10934566705639752458

namespace A276866

/-- `Δ[floor(ϕ*2*n)]+gcd(n, n+1)` -/
def P10934566705639752458.Spec : Prop :=
  ∀ n, P10934566705639752458.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P12730388271314702300

`Δ[floor(ϕ*and(2*n+1, 2*n))]+1`
-/

namespace A276866.P12730388271314702300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (Nat.land (2 * n + 1) (2 * n) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A276866.P12730388271314702300

namespace A276866

/-- `Δ[floor(ϕ*and(2*n+1, 2*n))]+1` -/
def P12730388271314702300.Spec : Prop :=
  ∀ n, P12730388271314702300.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P1138749720515213800

`A081147(n)+2`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276866

/-- `A081147(n)+2` -/
def P1138749720515213800.Spec : Prop :=
  ∀ n, P1138749720515213800.a n = A276866 (n + 1)

theorem P1138749720515213800.correct : P1138749720515213800.Spec := by
  intro n
  simp only [A276866, Nat.add_sub_cancel]

end A276866

/-! ## A276866.P14514564220044268168

`Δ[A276854(n)]+1`
-/

namespace A276866.P14514564220044268168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A276866.P14514564220044268168

namespace A276866

/-- `Δ[A276854(n)]+1` -/
def P14514564220044268168.Spec : Prop :=
  ∀ n, P14514564220044268168.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P17578075899788461459

`5-Δ[A195172(n)]`
-/

namespace A276866.P17578075899788461459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (f1 (n + 1) - f1 n)

end

end A276866.P17578075899788461459

namespace A276866

/-- `5-Δ[A195172(n)]` -/
def P17578075899788461459.Spec : Prop :=
  ∀ n, P17578075899788461459.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P7670089706324414782

`A276863(n+1)+1`
-/

namespace A276866.P7670089706324414782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276863 (n + 1) + 1

end

end A276866.P7670089706324414782

namespace A276866

/-- `A276863(n+1)+1` -/
def P7670089706324414782.Spec : Prop :=
  ∀ n, P7670089706324414782.a n = A276866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7670089706324414782.correct : P7670089706324414782.Spec := by
  sequence_tactic Tactics.unfold_references [A276866] [A276866.P7670089706324414782.a, A276866.P1138749720515213800.a] [A081147, A081147.P562166116975668183.a, A276863, A276863.P5985261516785406471.a] {features := ["sqrt"]}

end A276866

/-! ## A276866.P8067555081807654996

`A188187(n+1)+4`
-/

namespace A276866.P8067555081807654996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188187 (n + 1) + 4

end

end A276866.P8067555081807654996

namespace A276866

/-- `A188187(n+1)+4` -/
def P8067555081807654996.Spec : Prop :=
  ∀ n, P8067555081807654996.a n = A276866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8067555081807654996.correct : P8067555081807654996.Spec := by
  sequence_tactic Tactics.unfold_references [A276866] [A276866.P8067555081807654996.a, A276866.P1138749720515213800.a] [A081147, A081147.P562166116975668183.a, A188187, A188187.P4964063636311275739.a] {features := ["sqrt"]}

end A276866

/-! ## A276866.P12724509201468742788

`A000032(Δ[floor(n*sqrt(5))])+1`
-/

namespace A276866.P12724509201468742788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f1 (n + 1) - f1 n).toNat + 1

end

end A276866.P12724509201468742788

namespace A276866

/-- `A000032(Δ[floor(n*sqrt(5))])+1` -/
def P12724509201468742788.Spec : Prop :=
  ∀ n, P12724509201468742788.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P11980451755233075179

`A000041(Δ[floor(n*sqrt(5))])+2`
-/

namespace A276866.P11980451755233075179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f1 (n + 1) - f1 n).toNat + 2

end

end A276866.P11980451755233075179

namespace A276866

/-- `A000041(Δ[floor(n*sqrt(5))])+2` -/
def P11980451755233075179.Spec : Prop :=
  ∀ n, P11980451755233075179.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P1656560948329963480

`A000045(Δ[floor(n*sqrt(5))])+3`
-/

namespace A276866.P1656560948329963480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f1 (n + 1) - f1 n).toNat + 3

end

end A276866.P1656560948329963480

namespace A276866

/-- `A000045(Δ[floor(n*sqrt(5))])+3` -/
def P1656560948329963480.Spec : Prop :=
  ∀ n, P1656560948329963480.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P10140677416156351465

`A000005(Δ[floor(2*ϕ*n)])+2`
-/

namespace A276866.P10140677416156351465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f1 (n + 1) - f1 n).toNat + 2

end

end A276866.P10140677416156351465

namespace A276866

/-- `A000005(Δ[floor(2*ϕ*n)])+2` -/
def P10140677416156351465.Spec : Prop :=
  ∀ n, P10140677416156351465.a n = A276866 (n + 1)

end A276866

/-! ## A276866.P18113792748711319897

`A007318(Δ[floor(2*ϕ*n)])+3`
-/

namespace A276866.P18113792748711319897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (f1 (n + 1) - f1 n).toNat + 3

end

end A276866.P18113792748711319897

namespace A276866

/-- `A007318(Δ[floor(2*ϕ*n)])+3` -/
def P18113792748711319897.Spec : Prop :=
  ∀ n, P18113792748711319897.a n = A276866 (n + 1)

end A276866

/-!
# A276867: First differences of the Beatty sequence A003231 for 2 + phi, where phi = golden ratio = (1 + sqrt(5))/2.

The programs for A276867, the canonical program `A276867.P14306164310346220883` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276867 has offset 1).

The definition of A276867 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276867.P10191499583673321343

`Δ[floor((ϕ+2)*n)]`
-/

namespace A276867.P10191499583673321343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.goldenRatio + 2) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276867.P10191499583673321343

namespace A276867

/-- `Δ[floor((ϕ+2)*n)]` -/
def P10191499583673321343.Spec : Prop :=
  ∀ n, P10191499583673321343.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P17350367381715395869

`a(Δ[floor(n/ϕ)])` with `a(0)=3, a(1)=4`
-/

namespace A276867.P17350367381715395869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 4] fun n a =>
  a (f1 (n + 1) - f1 n).toNat

end

end A276867.P17350367381715395869

namespace A276867

/-- `a(Δ[floor(n/ϕ)])` -/
def P17350367381715395869.Spec : Prop :=
  ∀ n, (P17350367381715395869.a n : ℤ) = A276867 (n + 1)

end A276867

/-! ## A276867.P18116370291442629542

`∑{d}[Δ[floor(n*ϕ²)], #]`
-/

namespace A276867.P18116370291442629542
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A276867.P18116370291442629542

namespace A276867

/-- `∑{d}[Δ[floor(n*ϕ²)], #]` -/
def P18116370291442629542.Spec : Prop :=
  ∀ n, (P18116370291442629542.a n : ℤ) = A276867 (n + 1)

end A276867

/-! ## A276867.P4327831807673093693

`row(Δ[floor(n/ϕ)]+9)`
-/

namespace A276867.P4327831807673093693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (f1 (n + 1) - f1 n + 9).toNat

end

end A276867.P4327831807673093693

namespace A276867

/-- `row(Δ[floor(n/ϕ)]+9)` -/
def P4327831807673093693.Spec : Prop :=
  ∀ n, (P4327831807673093693.a n : ℤ) = A276867 (n + 1)

end A276867

/-! ## A276867.P10697846012854666666

`abs(xor(Δ[floor(n/ϕ)], -3))`
-/

namespace A276867.P10697846012854666666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (f1 (n + 1) - f1 n) (-3)|

end

end A276867.P10697846012854666666

namespace A276867

/-- `abs(xor(Δ[floor(n/ϕ)], -3))` -/
def P10697846012854666666.Spec : Prop :=
  ∀ n, P10697846012854666666.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P1254723771329236169

`runs[floor((n+1)/(ϕ+2))]`
-/

namespace A276867.P1254723771329236169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / (Real.goldenRatio + 2)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276867.P1254723771329236169

namespace A276867

/-- `runs[floor((n+1)/(ϕ+2))]` -/
def P1254723771329236169.Spec : Prop :=
  ∀ n, (P1254723771329236169.a n : ℤ) = A276867 (n + 1)

end A276867

/-! ## A276867.P2726079613080655490

`runs[n-a(a(n-1))]+2` with `a(0)=0`
-/

namespace A276867.P2726079613080655490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - f1 (f1 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 2

end

end A276867.P2726079613080655490

namespace A276867

/-- `runs[n-a(a(n-1))]+2` -/
def P2726079613080655490.Spec : Prop :=
  ∀ n, (P2726079613080655490.a n : ℤ) = A276867 (n + 1)

end A276867

/-! ## A276867.P4069676605050072098

`A282162(n)+1`
-/

namespace A276867.P4069676605050072098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282162 n + 1

end

end A276867.P4069676605050072098

namespace A276867

/-- `A282162(n)+1` -/
def P4069676605050072098.Spec : Prop :=
  ∀ n, P4069676605050072098.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P7271693136617077384

`A001468(n)+2`
-/

namespace A276867.P7271693136617077384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 n + 2

end

end A276867.P7271693136617077384

namespace A276867

/-- `A001468(n)+2` -/
def P7271693136617077384.Spec : Prop :=
  ∀ n, P7271693136617077384.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P1382922060677096900

`A096270(n)+3`
-/

namespace A276867.P1382922060677096900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n + 3

end

end A276867.P1382922060677096900

namespace A276867

/-- `A096270(n)+3` -/
def P1382922060677096900.Spec : Prop :=
  ∀ n, P1382922060677096900.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P3497652646596910394

`Δ[A026351(n)]+2`
-/

namespace A276867.P3497652646596910394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A276867.P3497652646596910394

namespace A276867

/-- `Δ[A026351(n)]+2` -/
def P3497652646596910394.Spec : Prop :=
  ∀ n, P3497652646596910394.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P2724320189017590814

`Δ[A066096(n)]+2`
-/

namespace A276867.P2724320189017590814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A276867.P2724320189017590814

namespace A276867

/-- `Δ[A066096(n)]+2` -/
def P2724320189017590814.Spec : Prop :=
  ∀ n, P2724320189017590814.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P10310683522980861293

`Δ[A276855(n)]-1`
-/

namespace A276867.P10310683522980861293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276855 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A276867.P10310683522980861293

namespace A276867

/-- `Δ[A276855(n)]-1` -/
def P10310683522980861293.Spec : Prop :=
  ∀ n, P10310683522980861293.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P15764402914565496193

`Δ[A060143(n)]+3`
-/

namespace A276867.P15764402914565496193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A276867.P15764402914565496193

namespace A276867

/-- `Δ[A060143(n)]+3` -/
def P15764402914565496193.Spec : Prop :=
  ∀ n, P15764402914565496193.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P5806958515057968397

`5-Δ[A195121(n)]`
-/

namespace A276867.P5806958515057968397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195121 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (f1 (n + 1) - f1 n)

end

end A276867.P5806958515057968397

namespace A276867

/-- `5-Δ[A195121(n)]` -/
def P5806958515057968397.Spec : Prop :=
  ∀ n, P5806958515057968397.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P7537730403880319312

`A276868(n+1)-1`
-/

namespace A276867.P7537730403880319312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276868 (n + 1) - 1

end

end A276867.P7537730403880319312

namespace A276867

/-- `A276868(n+1)-1` -/
def P7537730403880319312.Spec : Prop :=
  ∀ n, P7537730403880319312.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P551395140056180068

`A363057(Δ[n²])+2`
-/

namespace A276867.P551395140056180068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363057 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A276867.P551395140056180068

namespace A276867

/-- `A363057(Δ[n²])+2` -/
def P551395140056180068.Spec : Prop :=
  ∀ n, P551395140056180068.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P1979642367104602740

`A255176(A356749(n))`
-/

namespace A276867.P1979642367104602740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255176 (A356749 n).toNat

end

end A276867.P1979642367104602740

namespace A276867

/-- `A255176(A356749(n))` -/
def P1979642367104602740.Spec : Prop :=
  ∀ n, P1979642367104602740.a n = A276867 (n + 1)

end A276867

/-! ## A276867.P14306164310346220883

`A113311(A083368(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A276867

/-- `A113311(A083368(n+1))` -/
def P14306164310346220883.Spec : Prop :=
  ∀ n, P14306164310346220883.a n = A276867 (n + 1)

theorem P14306164310346220883.correct : P14306164310346220883.Spec := by
  intro n
  simp only [A276867, Nat.add_sub_cancel]

end A276867

/-! ## A276867.P339626123705418392

`A076662(n+1)+A057427(n)`
-/

namespace A276867.P339626123705418392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076662 (n + 1) + A057427 n

end

end A276867.P339626123705418392

namespace A276867

/-- `A076662(n+1)+A057427(n)` -/
def P339626123705418392.Spec : Prop :=
  ∀ n, P339626123705418392.a n = A276867 (n + 1)

end A276867

/-!
# A276868: First differences of the Beatty sequence A276855 for 3 + phi, where phi = golden ratio = (1 + sqrt(5))/2.

The programs for A276868, the canonical program `A276868.P13312452639279008275` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276868 has offset 1).

The definition of A276868 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276868.P109751584360656141

`3+Δ[floor(ϕ*n)]`
-/

namespace A276868.P109751584360656141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 + (f1 (n + 1) - f1 n)

end

end A276868.P109751584360656141

namespace A276868

/-- `3+Δ[floor(ϕ*n)]` -/
def P109751584360656141.Spec : Prop :=
  ∀ n, P109751584360656141.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P2909357695486903833

`or(4, Δ[floor(n/ϕ)])`
-/

namespace A276868.P2909357695486903833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (f1 (n + 1) - f1 n)

end

end A276868.P2909357695486903833

namespace A276868

/-- `or(4, Δ[floor(n/ϕ)])` -/
def P2909357695486903833.Spec : Prop :=
  ∀ n, P2909357695486903833.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P745433515921031292

`xor(4, Δ[floor(n/ϕ)])`
-/

namespace A276868.P745433515921031292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (f1 (n + 1) - f1 n)

end

end A276868.P745433515921031292

namespace A276868

/-- `xor(4, Δ[floor(n/ϕ)])` -/
def P745433515921031292.Spec : Prop :=
  ∀ n, P745433515921031292.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P2674967746555087484

`a(Δ[floor(n/ϕ)])` with `a(0)=4, a(1)=5`
-/

namespace A276868.P2674967746555087484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 5] fun n a =>
  a (f1 (n + 1) - f1 n).toNat

end

end A276868.P2674967746555087484

namespace A276868

/-- `a(Δ[floor(n/ϕ)])` -/
def P2674967746555087484.Spec : Prop :=
  ∀ n, (P2674967746555087484.a n : ℤ) = A276868 (n + 1)

end A276868

/-! ## A276868.P11801121839168994697

`and(5, Δ[floor(n/ϕ)]-2)`
-/

namespace A276868.P11801121839168994697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 5 (f1 (n + 1) - f1 n - 2)

end

end A276868.P11801121839168994697

namespace A276868

/-- `and(5, Δ[floor(n/ϕ)]-2)` -/
def P11801121839168994697.Spec : Prop :=
  ∀ n, P11801121839168994697.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P12842258334255113092

`runs[floor((n+1)/(ϕ+3))]`
-/

namespace A276868.P12842258334255113092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / (Real.goldenRatio + 3)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276868.P12842258334255113092

namespace A276868

/-- `runs[floor((n+1)/(ϕ+3))]` -/
def P12842258334255113092.Spec : Prop :=
  ∀ n, (P12842258334255113092.a n : ℤ) = A276868 (n + 1)

end A276868

/-! ## A276868.P10996264118658717827

`runs[n-a(a(n-1))]+3` with `a(0)=0`
-/

namespace A276868.P10996264118658717827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - f1 (f1 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 3

end

end A276868.P10996264118658717827

namespace A276868

/-- `runs[n-a(a(n-1))]+3` -/
def P10996264118658717827.Spec : Prop :=
  ∀ n, (P10996264118658717827.a n : ℤ) = A276868 (n + 1)

end A276868

/-! ## A276868.P13312452639279008275

`Δ[A276855(n)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276868

/-- `Δ[A276855(n)]` -/
def P13312452639279008275.Spec : Prop :=
  ∀ n, P13312452639279008275.a n = A276868 (n + 1)

theorem P13312452639279008275.correct : P13312452639279008275.Spec := by
  intro n
  simp only [A276868, Nat.add_sub_cancel]

end A276868

/-! ## A276868.P6648704448446728181

`A026351(Δ[A026351(n)]+1)`
-/

namespace A276868.P6648704448446728181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (f1 (n + 1) - f1 n + 1).toNat

end

end A276868.P6648704448446728181

namespace A276868

/-- `A026351(Δ[A026351(n)]+1)` -/
def P6648704448446728181.Spec : Prop :=
  ∀ n, P6648704448446728181.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P15846812842949034949

`A195122(Δ[A066096(n)]+2)`
-/

namespace A276868.P15846812842949034949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195122 (f1 (n + 1) - f1 n + 2).toNat

end

end A276868.P15846812842949034949

namespace A276868

/-- `A195122(Δ[A066096(n)]+2)` -/
def P15846812842949034949.Spec : Prop :=
  ∀ n, P15846812842949034949.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P16170691286401748476

`A004956(A004957(n+1)-A026352(n))`
-/

namespace A276868.P16170691286401748476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (A004957 (n + 1) - A026352 n).toNat

end

end A276868.P16170691286401748476

namespace A276868

/-- `A004956(A004957(n+1)-A026352(n))` -/
def P16170691286401748476.Spec : Prop :=
  ∀ n, P16170691286401748476.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P173392960233510433

`A134299(A019446(n+1)-A060143(n))`
-/

namespace A276868.P173392960233510433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134299 (A019446 (n + 1) - A060143 n).toNat

end

end A276868.P173392960233510433

namespace A276868

/-- `A134299(A019446(n+1)-A060143(n))` -/
def P173392960233510433.Spec : Prop :=
  ∀ n, P173392960233510433.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P4130478739417809539

`dr(Δ[A022423(n)]+2)`
-/

namespace A276868.P4130478739417809539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022423 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n + 2)

end

end A276868.P4130478739417809539

namespace A276868

/-- `dr(Δ[A022423(n)]+2)` -/
def P4130478739417809539.Spec : Prop :=
  ∀ n, (P4130478739417809539.a n : ℤ) = A276868 (n + 1)

end A276868

/-! ## A276868.P4577261972263819629

`A110007(2*A022342(n+2))`
-/

namespace A276868.P4577261972263819629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110007 (2 * A022342 (n + 2)).toNat

end

end A276868.P4577261972263819629

namespace A276868

/-- `A110007(2*A022342(n+2))` -/
def P4577261972263819629.Spec : Prop :=
  ∀ n, P4577261972263819629.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P14452100304210430105

`A038150(A047924(A035614(A047924(n))))`
-/

namespace A276868.P14452100304210430105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038150 (A047924 (A035614 (A047924 n).toNat).toNat).toNat

end

end A276868.P14452100304210430105

namespace A276868

/-- `A038150(A047924(A035614(A047924(n))))` -/
def P14452100304210430105.Spec : Prop :=
  ∀ n, P14452100304210430105.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P6588732011781184770

`A110007(A004938(n+1))`
-/

namespace A276868.P6588732011781184770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110007 (A004938 (n + 1)).toNat

end

end A276868.P6588732011781184770

namespace A276868

/-- `A110007(A004938(n+1))` -/
def P6588732011781184770.Spec : Prop :=
  ∀ n, P6588732011781184770.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P3729649257801470917

`A276866(A151915(n+1))`
-/

namespace A276868.P3729649257801470917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276866 (A151915 (n + 1)).toNat

end

end A276868.P3729649257801470917

namespace A276868

/-- `A276866(A151915(n+1))` -/
def P3729649257801470917.Spec : Prop :=
  ∀ n, P3729649257801470917.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P10619876797234612338

`A153130(A365808(n+2))`
-/

namespace A276868.P10619876797234612338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153130 (A365808 (n + 2)).toNat

end

end A276868.P10619876797234612338

namespace A276868

/-- `A153130(A365808(n+2))` -/
def P10619876797234612338.Spec : Prop :=
  ∀ n, P10619876797234612338.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P16799467898647354227

`A010710(A345291(n))`
-/

namespace A276868.P16799467898647354227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010710 (A345291 n).toNat

end

end A276868.P16799467898647354227

namespace A276868

/-- `A010710(A345291(n))` -/
def P16799467898647354227.Spec : Prop :=
  ∀ n, P16799467898647354227.a n = A276868 (n + 1)

end A276868

/-! ## A276868.P13006581741701094781

`A158570(A380358(n+1))`
-/

namespace A276868.P13006581741701094781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158570 (A380358 (n + 1)).toNat

end

end A276868.P13006581741701094781

namespace A276868

/-- `A158570(A380358(n+1))` -/
def P13006581741701094781.Spec : Prop :=
  ∀ n, P13006581741701094781.a n = A276868 (n + 1)

end A276868

/-!
# A276869: First differences of the Beatty sequence A182769 for 2 + sqrt(1/2).

The programs for A276869, the canonical program `A276869.P5574487162763271941` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276869 has offset 1).

The definition of A276869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276869.P17860448263466729054

`2+Δ[floor(n/sqrt(2))]`
-/

namespace A276869.P17860448263466729054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + (f1 (n + 1) - f1 n)

end

end A276869.P17860448263466729054

namespace A276869

/-- `2+Δ[floor(n/sqrt(2))]` -/
def P17860448263466729054.Spec : Prop :=
  ∀ n, P17860448263466729054.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P10540934373978427057

`or(2, Δ[floor(n/sqrt(2))])`
-/

namespace A276869.P10540934373978427057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (n + 1) - f1 n)

end

end A276869.P10540934373978427057

namespace A276869

/-- `or(2, Δ[floor(n/sqrt(2))])` -/
def P10540934373978427057.Spec : Prop :=
  ∀ n, P10540934373978427057.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P13632094169171901760

`xor(2, Δ[floor(n/sqrt(2))])`
-/

namespace A276869.P13632094169171901760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (f1 (n + 1) - f1 n)

end

end A276869.P13632094169171901760

namespace A276869

/-- `xor(2, Δ[floor(n/sqrt(2))])` -/
def P13632094169171901760.Spec : Prop :=
  ∀ n, P13632094169171901760.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P10751514006017515423

`a(Δ[floor(n/sqrt(2))])` with `a(0)=2, a(1)=3`
-/

namespace A276869.P10751514006017515423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (f1 (n + 1) - f1 n).toNat

end

end A276869.P10751514006017515423

namespace A276869

/-- `a(Δ[floor(n/sqrt(2))])` -/
def P10751514006017515423.Spec : Prop :=
  ∀ n, (P10751514006017515423.a n : ℤ) = A276869 (n + 1)

end A276869

/-! ## A276869.P5061290544166923340

`and(3, Δ[floor(n/sqrt(2))]-2)`
-/

namespace A276869.P5061290544166923340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (f1 (n + 1) - f1 n - 2)

end

end A276869.P5061290544166923340

namespace A276869

/-- `and(3, Δ[floor(n/sqrt(2))]-2)` -/
def P5061290544166923340.Spec : Prop :=
  ∀ n, P5061290544166923340.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P3182554204043320024

`Δ[ceil(sqrt(or(1, n²)/2)+n)+n]`
-/

namespace A276869.P3182554204043320024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((Nat.lor 1 (n ^ 2) : ℚ) / 2 : ℝ) + (n : ℝ)⌉ + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276869.P3182554204043320024

namespace A276869

/-- `Δ[ceil(sqrt(or(1, n²)/2)+n)+n]` -/
def P3182554204043320024.Spec : Prop :=
  ∀ n, P3182554204043320024.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P5574487162763271941

`A195128(3-Δ[A195128(n)])`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276869

/-- `A195128(3-Δ[A195128(n)])` -/
def P5574487162763271941.Spec : Prop :=
  ∀ n, P5574487162763271941.a n = A276869 (n + 1)

theorem P5574487162763271941.correct : P5574487162763271941.Spec := by
  intro n
  simp only [A276869, Nat.add_sub_cancel]

end A276869

/-! ## A276869.P8975340335665257577

`A119809(A049472(n+1)-A049472(n))`
-/

namespace A276869.P8975340335665257577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119809 ((A049472 (n + 1) - A049472 n).toNat + 1)

end

end A276869.P8975340335665257577

namespace A276869

/-- `A119809(A049472(n+1)-A049472(n))` -/
def P8975340335665257577.Spec : Prop :=
  ∀ n, P8975340335665257577.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P12160741482788961267

`A083047(A080755(n+1)-A083088(n))`
-/

namespace A276869.P12160741482788961267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083047 (A080755 (n + 1) - A083088 n).toNat

end

end A276869.P12160741482788961267

namespace A276869

/-- `A083047(A080755(n+1)-A083088(n))` -/
def P12160741482788961267.Spec : Prop :=
  ∀ n, P12160741482788961267.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P11445240559877919602

`A188937(A080755(n+1)-A083088(n))`
-/

namespace A276869.P11445240559877919602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188937 (A080755 (n + 1) - A083088 n).toNat

end

end A276869.P11445240559877919602

namespace A276869

/-- `A188937(A080755(n+1)-A083088(n))` -/
def P11445240559877919602.Spec : Prop :=
  ∀ n, P11445240559877919602.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P9471308132865718566

`Δ[A083088(n)+n]`
-/

namespace A276869.P9471308132865718566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276869.P9471308132865718566

namespace A276869

/-- `Δ[A083088(n)+n]` -/
def P9471308132865718566.Spec : Prop :=
  ∀ n, P9471308132865718566.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P1907663420847456297

`A000040(Δ[A285077(n+1)])`
-/

namespace A276869.P1907663420847456297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (n + 1) - f1 n).toNat

end

end A276869.P1907663420847456297

namespace A276869

/-- `A000040(Δ[A285077(n+1)])` -/
def P1907663420847456297.Spec : Prop :=
  ∀ n, P1907663420847456297.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P17942087390733500828

`A285077(Δ[A285077(n+1)])`
-/

namespace A276869.P17942087390733500828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (f1 (n + 1) - f1 n).toNat

end

end A276869.P17942087390733500828

namespace A276869

/-- `A285077(Δ[A285077(n+1)])` -/
def P17942087390733500828.Spec : Prop :=
  ∀ n, P17942087390733500828.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P5500392403703129199

`A010693(A036697(n+1))`
-/

namespace A276869.P5500392403703129199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 (A036697 (n + 1)).toNat

end

end A276869.P5500392403703129199

namespace A276869

/-- `A010693(A036697(n+1))` -/
def P5500392403703129199.Spec : Prop :=
  ∀ n, P5500392403703129199.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P15399362419789727238

`A176059(A036694(n+1))`
-/

namespace A276869.P15399362419789727238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176059 (A036694 (n + 1)).toNat

end

end A276869.P15399362419789727238

namespace A276869

/-- `A176059(A036694(n+1))` -/
def P15399362419789727238.Spec : Prop :=
  ∀ n, P15399362419789727238.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P11673672506370051442

`A097509(A083088(n))`
-/

namespace A276869.P11673672506370051442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097509 (A083088 n).toNat

end

end A276869.P11673672506370051442

namespace A276869

/-- `A097509(A083088(n))` -/
def P11673672506370051442.Spec : Prop :=
  ∀ n, P11673672506370051442.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P16447895975448524179

`A276862(A049472(n)+n+1)`
-/

namespace A276869.P16447895975448524179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276862 (A049472 n + (n + 1 : ℤ)).toNat

end

end A276869.P16447895975448524179

namespace A276869

/-- `A276862(A049472(n)+n+1)` -/
def P16447895975448524179.Spec : Prop :=
  ∀ n, P16447895975448524179.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P14092028060343472479

`p?[Δ[A286805(n+1)]]`
-/

namespace A276869.P14092028060343472479
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286805 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276869.P14092028060343472479

namespace A276869

/-- `p?[Δ[A286805(n+1)]]` -/
def P14092028060343472479.Spec : Prop :=
  ∀ n, P14092028060343472479.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P12679308486032137298

`A110012(A003151(n+1))`
-/

namespace A276869.P12679308486032137298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110012 (A003151 (n + 1)).toNat

end

end A276869.P12679308486032137298

namespace A276869

/-- `A110012(A003151(n+1))` -/
def P12679308486032137298.Spec : Prop :=
  ∀ n, P12679308486032137298.a n = A276869 (n + 1)

end A276869

/-! ## A276869.P16856150028629334724

`runs[fp[A182769(n+1)]]`
-/

namespace A276869.P16856150028629334724
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182769 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276869.P16856150028629334724

namespace A276869

/-- `runs[fp[A182769(n+1)]]` -/
def P16856150028629334724.Spec : Prop :=
  ∀ n, (P16856150028629334724.a n : ℤ) = A276869 (n + 1)

end A276869

/-!
# A276870: First differences of the Beatty sequence A110117 for sqrt(2) + sqrt(3).

The programs for A276870, the canonical program `A276870.P6187380761647955707` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276870 has offset 1).

The definition of A276870 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276870.P6187380761647955707

`floor((n+1)*(sqrt(2)+sqrt(3)))-floor(n*(sqrt(2)+sqrt(3)))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276870

/-- `floor((n+1)*(sqrt(2)+sqrt(3)))-floor(n*(sqrt(2)+sqrt(3)))` -/
def P6187380761647955707.Spec : Prop :=
  ∀ n, P6187380761647955707.a n = A276870 (n + 1)

theorem P6187380761647955707.correct : P6187380761647955707.Spec := by
  intro n
  simp only [A276870, Nat.add_sub_cancel]

end A276870

/-! ## A276870.P1000992182524491266

`Δ[comp[A110118(n+1)]]`
-/

namespace A276870.P1000992182524491266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110118 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A276870.P1000992182524491266

namespace A276870

/-- `Δ[comp[A110118(n+1)]]` -/
def P1000992182524491266.Spec : Prop :=
  ∀ n, P1000992182524491266.a n = A276870 (n + 1)

end A276870

/-! ## A276870.P11922568523893030158

`runs[A172264(1+n)]`
-/

namespace A276870.P11922568523893030158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172264 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276870.P11922568523893030158

namespace A276870

/-- `runs[A172264(1+n)]` -/
def P11922568523893030158.Spec : Prop :=
  ∀ n, (P11922568523893030158.a n : ℤ) = A276870 (n + 1)

end A276870

/-! ## A276870.P17278769071800805281

`runs[A187386(n+1)-n]`
-/

namespace A276870.P17278769071800805281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187386 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A276870.P17278769071800805281

namespace A276870

/-- `runs[A187386(n+1)-n]` -/
def P17278769071800805281.Spec : Prop :=
  ∀ n, (P17278769071800805281.a n : ℤ) = A276870 (n + 1)

end A276870

/-!
# A276871: Sums-complement of the Beatty sequence for sqrt(5).

The programs for A276871, the canonical program `A276871.P3848731953767796025` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276871 has offset 1).

The definition of A276871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276871.P3848731953767796025

`2*floor(n*ϕ^3)+1+n`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276871

/-- `2*floor(n*ϕ^3)+1+n` -/
def P3848731953767796025.Spec : Prop :=
  ∀ n, P3848731953767796025.a n = A276871 (n + 1)

theorem P3848731953767796025.correct : P3848731953767796025.Spec := by
  intro n
  simp only [A276871, Nat.add_sub_cancel]

end A276871

/-! ## A276871.P9726698196706179713

`∑[A189926(runs[ceil(n/ϕ^3)])]`
-/

namespace A276871.P9726698196706179713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio ^ 3⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189926 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276871.P9726698196706179713

namespace A276871

/-- `∑[A189926(runs[ceil(n/ϕ^3)])]` -/
def P9726698196706179713.Spec : Prop :=
  ∀ n, P9726698196706179713.a n = A276871 (n + 1)

end A276871

/-! ## A276871.P15991289993291639033

`(A188219(n+1)+n-2)/2`
-/

namespace A276871.P15991289993291639033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188219 (n + 1) + ((n : ℤ) - 2) : ℚ) / 2

end

end A276871.P15991289993291639033

namespace A276871

/-- `(A188219(n+1)+n-2)/2` -/
def P15991289993291639033.Spec : Prop :=
  ∀ n, P15991289993291639033.a n = (A276871 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15991289993291639033.correct : P15991289993291639033.Spec := by
  sequence_tactic Tactics.unfold_references [A276871] [A276871.P15991289993291639033.a, A276871.P3848731953767796025.a] [A188219, A188219.P16386606638110437926.a] {features := []}

end A276871

/-! ## A276871.P14460923565312677746

`2*(A004976(n)+(n+1)/2)`
-/

namespace A276871.P14460923565312677746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A004976 n : ℚ) + (n + 1 : ℚ) / 2)

end

end A276871.P14460923565312677746

namespace A276871

/-- `2*(A004976(n)+(n+1)/2)` -/
def P14460923565312677746.Spec : Prop :=
  ∀ n, P14460923565312677746.a n = (A276871 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14460923565312677746.correct : P14460923565312677746.Spec := by
  sequence_tactic Tactics.unfold_references [A276871] [A276871.P14460923565312677746.a, A276871.P3848731953767796025.a] [A004976, A004976.P17859778821686246181.a] {features := []}

end A276871

/-! ## A276871.P975055975913833930

`abs(n-A284621(Δ[n²]))`
-/

namespace A276871.P975055975913833930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A284621 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A276871.P975055975913833930

namespace A276871

/-- `abs(n-A284621(Δ[n²]))` -/
def P975055975913833930.Spec : Prop :=
  ∀ n, P975055975913833930.a n = A276871 (n + 1)

end A276871

/-! ## A276871.P1826481006498718911

`abs(A288713(2*n+1)-(n+2))`
-/

namespace A276871.P1826481006498718911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288713 (2 * n + 1) - (n + 2 : ℤ)|

end

end A276871.P1826481006498718911

namespace A276871

/-- `abs(A288713(2*n+1)-(n+2))` -/
def P1826481006498718911.Spec : Prop :=
  ∀ n, P1826481006498718911.a n = A276871 (n + 1)

end A276871

/-! ## A276871.P9004550162910471682

`A190511(A276854(n)+n+1)`
-/

namespace A276871.P9004550162910471682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190511 (A276854 n + (n + 1 : ℤ)).toNat

end

end A276871.P9004550162910471682

namespace A276871

/-- `A190511(A276854(n)+n+1)` -/
def P9004550162910471682.Spec : Prop :=
  ∀ n, P9004550162910471682.a n = A276871 (n + 1)

end A276871

/-! ## A276871.P9944656248128398399

`A276884(A016861(n))`
-/

namespace A276871.P9944656248128398399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276884 (A016861 n).toNat

end

end A276871.P9944656248128398399

namespace A276871

/-- `A276884(A016861(n))` -/
def P9944656248128398399.Spec : Prop :=
  ∀ n, P9944656248128398399.a n = A276871 (n + 1)

end A276871

/-! ## A276871.P5831703358509062237

`A108598(floor(2*n*ϕ²)+1)`
-/

namespace A276871.P5831703358509062237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108598 (⌊(2 * n : ℝ) * Real.goldenRatio ^ 2⌋ + 1).toNat

end

end A276871.P5831703358509062237

namespace A276871

/-- `A108598(floor(2*n*ϕ²)+1)` -/
def P5831703358509062237.Spec : Prop :=
  ∀ n, P5831703358509062237.a n = A276871 (n + 1)

end A276871

/-! ## A276871.P13021352893186152606

`A190723(A284624(2*n+1))/2`
-/

namespace A276871.P13021352893186152606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190723 (A284624 (2 * n + 1)).toNat : ℚ) / 2

end

end A276871.P13021352893186152606

namespace A276871

/-- `A190723(A284624(2*n+1))/2` -/
def P13021352893186152606.Spec : Prop :=
  ∀ n, P13021352893186152606.a n = (A276871 (n + 1) : ℚ)

end A276871

/-!
# A276872: Sums-complement of the Beatty sequence for sqrt(6).

The programs for A276872, the canonical program `A276872.P15415767304334447933` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276872 has offset 1).

The definition of A276872 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276872.P15415767304334447933

`or(1, floor(n*sqrt(6)))+3*n`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276872

/-- `or(1, floor(n*sqrt(6)))+3*n` -/
def P15415767304334447933.Spec : Prop :=
  ∀ n, P15415767304334447933.a n = A276872 (n + 1)

theorem P15415767304334447933.correct : P15415767304334447933.Spec := by
  intro n
  simp only [A276872, Nat.add_sub_cancel]

end A276872

/-! ## A276872.P4290764494771408191

`2*floor(n/(sqrt(6)-2))+1+n`
-/

namespace A276872.P4290764494771408191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(n : ℝ) / (Real.sqrt (6 : ℝ) - 2)⌋ + 1 + (n : ℤ)

end

end A276872.P4290764494771408191

namespace A276872

/-- `2*floor(n/(sqrt(6)-2))+1+n` -/
def P4290764494771408191.Spec : Prop :=
  ∀ n, P4290764494771408191.a n = A276872 (n + 1)

end A276872

/-! ## A276872.P15881084639610146346

`comp[∪[A022840(n+1), A198083(n)]]`
-/

namespace A276872.P15881084639610146346
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022840 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198083 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A276872.P15881084639610146346

namespace A276872

/-- `comp[∪[A022840(n+1), A198083(n)]]` -/
def P15881084639610146346.Spec : Prop :=
  ∀ n, (P15881084639610146346.a n : ℤ) = A276872 (n + 1)

end A276872

/-! ## A276872.P17652154811765391006

`comp[∪[A198083(n+1)-1, A198083(n)]]`
-/

namespace A276872.P17652154811765391006
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198083 (n + 1) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198083 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A276872.P17652154811765391006

namespace A276872

/-- `comp[∪[A198083(n+1)-1, A198083(n)]]` -/
def P17652154811765391006.Spec : Prop :=
  ∀ n, (P17652154811765391006.a n : ℤ) = A276872 (n + 1)

end A276872

/-! ## A276872.P5746983300664962118

`A138235(comp[A198083(n)-n])`
-/

namespace A276872.P5746983300664962118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198083 n - (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138235 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A276872.P5746983300664962118

namespace A276872

/-- `A138235(comp[A198083(n)-n])` -/
def P5746983300664962118.Spec : Prop :=
  ∀ n, P5746983300664962118.a n = A276872 (n + 1)

end A276872

/-! ## A276872.P7683345380886423942

`∩[A138235(n+1), comp[A198083(n)]]`
-/

namespace A276872.P7683345380886423942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138235 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198083 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A276872.P7683345380886423942

namespace A276872

/-- `∩[A138235(n+1), comp[A198083(n)]]` -/
def P7683345380886423942.Spec : Prop :=
  ∀ n, (P7683345380886423942.a n : ℤ) = A276872 (n + 1)

end A276872

/-! ## A276872.P2705271610597807020

`comp[∪[A277644(2*(n+1)), A198083(n)]]`
-/

namespace A276872.P2705271610597807020
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277644 (2 * (n + 1))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198083 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A276872.P2705271610597807020

namespace A276872

/-- `comp[∪[A277644(2*(n+1)), A198083(n)]]` -/
def P2705271610597807020.Spec : Prop :=
  ∀ n, (P2705271610597807020.a n : ℤ) = A276872 (n + 1)

end A276872

/-!
# A276873: Sums-complement of the Beatty sequence for sqrt(7).

The programs for A276873, the canonical program `A276873.P4252432309740924629` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276873 has offset 1).

The definition of A276873 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6458 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276873.P4252432309740924629

`comp[∪[A022841(n+1), A198084(n)]]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276873

/-- `comp[∪[A022841(n+1), A198084(n)]]` -/
def P4252432309740924629.Spec : Prop :=
  ∀ n, (P4252432309740924629.a n : ℤ) = A276873 (n + 1)

theorem P4252432309740924629.correct : P4252432309740924629.Spec := by
  intro n
  simp only [A276873, Nat.add_sub_cancel]

end A276873

/-! ## A276873.P1692412975028014044

`A285676(comp[A198084(n)-n])`
-/

namespace A276873.P1692412975028014044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198084 n - (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285676 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A276873.P1692412975028014044

namespace A276873

/-- `A285676(comp[A198084(n)-n])` -/
def P1692412975028014044.Spec : Prop :=
  ∀ n, P1692412975028014044.a n = A276873 (n + 1)

end A276873

/-! ## A276873.P3618065721215774477

`∩[A285676(n+1), A198084(n)+1]`
-/

namespace A276873.P3618065721215774477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198084 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276873.P3618065721215774477

namespace A276873

/-- `∩[A285676(n+1), A198084(n)+1]` -/
def P3618065721215774477.Spec : Prop :=
  ∀ n, (P3618065721215774477.a n : ℤ) = A276873 (n + 1)

end A276873

/-! ## A276873.P1781531596231248058

`record[Δ[A130518(A198084(n))]]`
-/

namespace A276873.P1781531596231248058
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A198084 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276873.P1781531596231248058

namespace A276873

/-- `record[Δ[A130518(A198084(n))]]` -/
def P1781531596231248058.Spec : Prop :=
  ∀ n, P1781531596231248058.a n = A276873 (n + 1)

end A276873

/-! ## A276873.P9182415390863088108

`comp[2*A286654(n+1)+n]`
-/

namespace A276873.P9182415390863088108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A286654 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276873.P9182415390863088108

namespace A276873

/-- `comp[2*A286654(n+1)+n]` -/
def P9182415390863088108.Spec : Prop :=
  ∀ n, (P9182415390863088108.a n : ℤ) = A276873 (n + 1)

end A276873

/-!
# A276874: Sums-complement of the Beatty sequence for sqrt(8).

The programs for A276874, the canonical program `A276874.P11158544068178089118` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276874 has offset 1).

The definition of A276874 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276874.P11158544068178089118

`or(1, floor(n*(1+sqrt(2))))+n`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276874

/-- `or(1, floor(n*(1+sqrt(2))))+n` -/
def P11158544068178089118.Spec : Prop :=
  ∀ n, P11158544068178089118.a n = A276874 (n + 1)

theorem P11158544068178089118.correct : P11158544068178089118.Spec := by
  intro n
  simp only [A276874, Nat.add_sub_cancel]

end A276874

/-! ## A276874.P6677100019904068793

`comp[and(2, floor((n+1)*sqrt(2)))+n]`
-/

namespace A276874.P6677100019904068793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276874.P6677100019904068793

namespace A276874

/-- `comp[and(2, floor((n+1)*sqrt(2)))+n]` -/
def P6677100019904068793.Spec : Prop :=
  ∀ n, (P6677100019904068793.a n : ℤ) = A276874 (n + 1)

end A276874

/-! ## A276874.P15348946283054790609

`comp[∪[A022842(n+1), A198263(n)]]`
-/

namespace A276874.P15348946283054790609
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022842 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198263 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A276874.P15348946283054790609

namespace A276874

/-- `comp[∪[A022842(n+1), A198263(n)]]` -/
def P15348946283054790609.Spec : Prop :=
  ∀ n, (P15348946283054790609.a n : ℤ) = A276874 (n + 1)

end A276874

/-! ## A276874.P4933327685596495166

`∩[A286323(n+1), A198263(n)+1]`
-/

namespace A276874.P4933327685596495166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198263 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276874.P4933327685596495166

namespace A276874

/-- `∩[A286323(n+1), A198263(n)+1]` -/
def P4933327685596495166.Spec : Prop :=
  ∀ n, (P4933327685596495166.a n : ℤ) = A276874 (n + 1)

end A276874

/-! ## A276874.P5292267469372423855

`∩[A022846(2*n+1), A188298(n+2)-1]`
-/

namespace A276874.P5292267469372423855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188298 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276874.P5292267469372423855

namespace A276874

/-- `∩[A022846(2*n+1), A188298(n+2)-1]` -/
def P5292267469372423855.Spec : Prop :=
  ∀ n, (P5292267469372423855.a n : ℤ) = A276874 (n + 1)

end A276874

/-! ## A276874.P11334624260560003351

`lt[A188297(n+1), A000035(A049473(n))]`
-/

namespace A276874.P11334624260560003351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188297 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A049473 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A276874.P11334624260560003351

namespace A276874

/-- `lt[A188297(n+1), A000035(A049473(n))]` -/
def P11334624260560003351.Spec : Prop :=
  ∀ n, (P11334624260560003351.a n : ℤ) = A276874 (n + 1)

end A276874

/-! ## A276874.P18252730277289789392

`comp[A062157(A195128(n))+n]`
-/

namespace A276874.P18252730277289789392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A195128 n).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276874.P18252730277289789392

namespace A276874

/-- `comp[A062157(A195128(n))+n]` -/
def P18252730277289789392.Spec : Prop :=
  ∀ n, (P18252730277289789392.a n : ℤ) = A276874 (n + 1)

end A276874

/-! ## A276874.P11483080669995932903

`comp[A028242(A292640(n+1))]`
-/

namespace A276874.P11483080669995932903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A292640 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276874.P11483080669995932903

namespace A276874

/-- `comp[A028242(A292640(n+1))]` -/
def P11483080669995932903.Spec : Prop :=
  ∀ n, (P11483080669995932903.a n : ℤ) = A276874 (n + 1)

end A276874

/-!
# A276875: Sums-complement of the Beatty sequence for e.

The programs for A276875, the canonical program `A276875.P14107209169557727267` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276875 has offset 1).

The definition of A276875 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7183 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276875.P14107209169557727267

`comp[∪[A022843(n), A121384(n)]]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276875

/-- `comp[∪[A022843(n), A121384(n)]]` -/
def P14107209169557727267.Spec : Prop :=
  ∀ n, (P14107209169557727267.a n : ℤ) = A276875 (n + 1)

theorem P14107209169557727267.correct : P14107209169557727267.Spec := by
  intro n
  simp only [A276875, Nat.add_sub_cancel]

end A276875

/-! ## A276875.P12756390825688469009

`∩[A054385(n+1), A121384(n)+1]`
-/

namespace A276875.P12756390825688469009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121384 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276875.P12756390825688469009

namespace A276875

/-- `∩[A054385(n+1), A121384(n)+1]` -/
def P12756390825688469009.Spec : Prop :=
  ∀ n, (P12756390825688469009.a n : ℤ) = A276875 (n + 1)

end A276875

/-! ## A276875.P9648886385311992644

`∩[A023444(A121384(n+1)), A121384(n)+1]`
-/

namespace A276875.P9648886385311992644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A121384 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121384 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276875.P9648886385311992644

namespace A276875

/-- `∩[A023444(A121384(n+1)), A121384(n)+1]` -/
def P9648886385311992644.Spec : Prop :=
  ∀ n, (P9648886385311992644.a n : ℤ) = A276875 (n + 1)

end A276875

/-! ## A276875.P9330628951007589350

`2*comp[A000210(1+n)]-n+1`
-/

namespace A276875.P9330628951007589350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000210 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ) + 1

end

end A276875.P9330628951007589350

namespace A276875

/-- `2*comp[A000210(1+n)]-n+1` -/
def P9330628951007589350.Spec : Prop :=
  ∀ n, P9330628951007589350.a n = A276875 (n + 1)

end A276875

/-! ## A276875.P6073827983704643378

`A054385(comp[A000210(n+1)]+1)`
-/

namespace A276875.P6073827983704643378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000210 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A276875.P6073827983704643378

namespace A276875

/-- `A054385(comp[A000210(n+1)]+1)` -/
def P6073827983704643378.Spec : Prop :=
  ∀ n, P6073827983704643378.a n = A276875 (n + 1)

end A276875

/-!
# A276876: Sums-complement of the Beatty sequence for 2e.

The programs for A276876, the canonical program `A276876.P1142380369076421876` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276876 has offset 1).

The definition of A276876 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276876.P1142380369076421876

`comp[∪[A121384(2*n), A276853(n)]]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276876

/-- `comp[∪[A121384(2*n), A276853(n)]]` -/
def P1142380369076421876.Spec : Prop :=
  ∀ n, (P1142380369076421876.a n : ℤ) = A276876 (n + 1)

theorem P1142380369076421876.correct : P1142380369076421876.Spec := by
  intro n
  simp only [A276876, Nat.add_sub_cancel]

end A276876

/-! ## A276876.P5452778816635441473

`record[A033999(A032634(n))+n]`
-/

namespace A276876.P5452778816635441473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A032634 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276876.P5452778816635441473

namespace A276876

/-- `record[A033999(A032634(n))+n]` -/
def P5452778816635441473.Spec : Prop :=
  ∀ n, P5452778816635441473.a n = A276876 (n + 1)

end A276876

/-! ## A276876.P16706539040428184564

`comp[A276853(n)-A276853(A059399(n+1))]`
-/

namespace A276876.P16706539040428184564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276853 n - A276853 (A059399 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276876.P16706539040428184564

namespace A276876

/-- `comp[A276853(n)-A276853(A059399(n+1))]` -/
def P16706539040428184564.Spec : Prop :=
  ∀ n, (P16706539040428184564.a n : ℤ) = A276876 (n + 1)

end A276876

/-!
# A276877: Sums-complement of the Beatty sequence for Pi.

The programs for A276877, the canonical program `A276877.P2634656633409970508` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276877 has offset 1).

The definition of A276877 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276877.P2634656633409970508

`lt[cot(n+1), tan(9)]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276877

/-- `lt[cot(n+1), tan(9)]` -/
def P2634656633409970508.Spec : Prop :=
  ∀ n, (P2634656633409970508.a n : ℤ) = A276877 (n + 1)

theorem P2634656633409970508.correct : P2634656633409970508.Spec := by
  intro n
  simp only [A276877, Nat.add_sub_cancel]

end A276877

/-! ## A276877.P4204620966614477630

`comp[lt[cos(2), cos(2*n)]]`
-/

namespace A276877.P4204620966614477630
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (2 : ℝ)

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (2 * n : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A276877.P4204620966614477630

namespace A276877

/-- `comp[lt[cos(2), cos(2*n)]]` -/
def P4204620966614477630.Spec : Prop :=
  ∀ n, (P4204620966614477630.a n : ℤ) = A276877 (n + 1)

end A276877

/-! ## A276877.P13819115797614415241

`comp[lt[cot(2), cot(n+1)]]`
-/

namespace A276877.P13819115797614415241
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (2 : ℝ)

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (n + 1 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A276877.P13819115797614415241

namespace A276877

/-- `comp[lt[cot(2), cot(n+1)]]` -/
def P13819115797614415241.Spec : Prop :=
  ∀ n, (P13819115797614415241.a n : ℤ) = A276877 (n + 1)

end A276877

/-!
# A276878: Sums-complement of the Beatty sequence for 2*Pi.

The programs for A276878, the canonical program `A276878.P18174690645732002020` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276878 has offset 1).

The definition of A276878 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276878.P18174690645732002020

`∪[A246293(n+1), A276877(n+1)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276878

/-- `∪[A246293(n+1), A276877(n+1)]` -/
def P18174690645732002020.Spec : Prop :=
  ∀ n, (P18174690645732002020.a n : ℤ) = A276878 (n + 1)

theorem P18174690645732002020.correct : P18174690645732002020.Spec := by
  intro n
  simp only [A276878, Nat.add_sub_cancel]

end A276878

/-! ## A276878.P8717554591100308824

`∪[A246444(n+1), A276877(n+1)]`
-/

namespace A276878.P8717554591100308824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276877 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A276878.P8717554591100308824

namespace A276878

/-- `∪[A246444(n+1), A276877(n+1)]` -/
def P8717554591100308824.Spec : Prop :=
  ∀ n, (P8717554591100308824.a n : ℤ) = A276878 (n + 1)

end A276878

/-!
# A276879: Sums-complement of the Beatty sequence for 1 + sqrt(2).

The programs for A276879, the canonical program `A276879.P10970740228062955951` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276879 has offset 1).

The definition of A276879 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2266 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276879.P10970740228062955951

`A188042(A188298(2*n+1)+n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A276879

/-- `A188042(A188298(2*n+1)+n)` -/
def P10970740228062955951.Spec : Prop :=
  ∀ n, P10970740228062955951.a n = A276879 (n + 1)

theorem P10970740228062955951.correct : P10970740228062955951.Spec := by
  intro n
  simp only [A276879, Nat.add_sub_cancel]

end A276879

/-! ## A276879.P5845043461390010211

`comp[A187968(n+1)]+1`
-/

namespace A276879.P5845043461390010211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187968 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A276879.P5845043461390010211

namespace A276879

/-- `comp[A187968(n+1)]+1` -/
def P5845043461390010211.Spec : Prop :=
  ∀ n, (P5845043461390010211.a n : ℤ) = A276879 (n + 1)

end A276879

/-! ## A276879.P10422250015001140680

`comp[A188040(1+n)-1]`
-/

namespace A276879.P10422250015001140680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188040 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276879.P10422250015001140680

namespace A276879

/-- `comp[A188040(1+n)-1]` -/
def P10422250015001140680.Spec : Prop :=
  ∀ n, (P10422250015001140680.a n : ℤ) = A276879 (n + 1)

end A276879

/-! ## A276879.P17134376051741858787

`A188040(A188039(n+1)-(n+1))`
-/

namespace A276879.P17134376051741858787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188040 (A188039 (n + 1) - (n + 1 : ℤ)).toNat

end

end A276879.P17134376051741858787

namespace A276879

/-- `A188040(A188039(n+1)-(n+1))` -/
def P17134376051741858787.Spec : Prop :=
  ∀ n, P17134376051741858787.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P7202075821540840537

`A003152(A258703(A003152(A001951(2*n)+1))+1)`
-/

namespace A276879.P7202075821540840537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (A258703 (A003152 (A001951 (2 * n) + 1).toNat).toNat + 1).toNat

end

end A276879.P7202075821540840537

namespace A276879

/-- `A003152(A258703(A003152(A001951(2*n)+1))+1)` -/
def P7202075821540840537.Spec : Prop :=
  ∀ n, P7202075821540840537.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P3991146488397499532

`A267458(A285075(2*n+1))+n`
-/

namespace A276879.P3991146488397499532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267458 (A285075 (2 * n + 1)).toNat + (n : ℤ)

end

end A276879.P3991146488397499532

namespace A276879

/-- `A267458(A285075(2*n+1))+n` -/
def P3991146488397499532.Spec : Prop :=
  ∀ n, P3991146488397499532.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P7257260925551657076

`A188039(n+1)-A188467(A188032(n+1))`
-/

namespace A276879.P7257260925551657076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188039 (n + 1) - A188467 (A188032 (n + 1)).toNat

end

end A276879.P7257260925551657076

namespace A276879

/-- `A188039(n+1)-A188467(A188032(n+1))` -/
def P7257260925551657076.Spec : Prop :=
  ∀ n, P7257260925551657076.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P13419952454441625570

`A188039(n+1)-A188068(A188074(n+1))`
-/

namespace A276879.P13419952454441625570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188039 (n + 1) - A188068 (A188074 (n + 1)).toNat

end

end A276879.P13419952454441625570

namespace A276879

/-- `A188039(n+1)-A188068(A188074(n+1))` -/
def P13419952454441625570.Spec : Prop :=
  ∀ n, P13419952454441625570.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P16525327687595044797

`comp[A327177(n)+n]`
-/

namespace A276879.P16525327687595044797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327177 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276879.P16525327687595044797

namespace A276879

/-- `comp[A327177(n)+n]` -/
def P16525327687595044797.Spec : Prop :=
  ∀ n, (P16525327687595044797.a n : ℤ) = A276879 (n + 1)

end A276879

/-! ## A276879.P16305953428787719058

`eq[0, A188038(n+1)]`
-/

namespace A276879.P16305953428787719058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188038 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276879.P16305953428787719058

namespace A276879

/-- `eq[0, A188038(n+1)]` -/
def P16305953428787719058.Spec : Prop :=
  ∀ n, (P16305953428787719058.a n : ℤ) = A276879 (n + 1)

end A276879

/-! ## A276879.P3155727183032654529

`lt[A188038(n+2), 1]+1`
-/

namespace A276879.P3155727183032654529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188038 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A276879.P3155727183032654529

namespace A276879

/-- `lt[A188038(n+2), 1]+1` -/
def P3155727183032654529.Spec : Prop :=
  ∀ n, (P3155727183032654529.a n : ℤ) = A276879 (n + 1)

end A276879

/-! ## A276879.P3697792121471769141

`lt[Δ[A285076(n+1)]², 1]`
-/

namespace A276879.P3697792121471769141
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285076 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A276879.P3697792121471769141

namespace A276879

/-- `lt[Δ[A285076(n+1)]², 1]` -/
def P3697792121471769141.Spec : Prop :=
  ∀ n, (P3697792121471769141.a n : ℤ) = A276879 (n + 1)

end A276879

/-! ## A276879.P12878302465079844715

`A023443(A188039(n+1))`
-/

namespace A276879.P12878302465079844715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A188039 (n + 1)).toNat

end

end A276879.P12878302465079844715

namespace A276879

/-- `A023443(A188039(n+1))` -/
def P12878302465079844715.Spec : Prop :=
  ∀ n, P12878302465079844715.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P15331441588675856900

`filter[A083088(n), A144611(#)]`
-/

namespace A276879.P15331441588675856900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144611 (f1 j).toNat = 1) n)

end

end A276879.P15331441588675856900

namespace A276879

/-- `filter[A083088(n), A144611(#)]` -/
def P15331441588675856900.Spec : Prop :=
  ∀ n, P15331441588675856900.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P5772613303387198385

`filter[A083088(n), A159684(#)]`
-/

namespace A276879.P5772613303387198385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A159684 (f1 j).toNat = 1) n)

end

end A276879.P5772613303387198385

namespace A276879

/-- `filter[A083088(n), A159684(#)]` -/
def P5772613303387198385.Spec : Prop :=
  ∀ n, P5772613303387198385.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P3821918853547752076

`filter[A003152(n+1), A285076(#)]`
-/

namespace A276879.P3821918853547752076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A285076 (f1 j).toNat = 1) n)

end

end A276879.P3821918853547752076

namespace A276879

/-- `filter[A003152(n+1), A285076(#)]` -/
def P3821918853547752076.Spec : Prop :=
  ∀ n, P3821918853547752076.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P17846568776261666259

`filter[A285078(n+1), A144611(#)]`
-/

namespace A276879.P17846568776261666259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144611 (f1 j).toNat = 1) n)

end

end A276879.P17846568776261666259

namespace A276879

/-- `filter[A285078(n+1), A144611(#)]` -/
def P17846568776261666259.Spec : Prop :=
  ∀ n, P17846568776261666259.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P7315610170473197727

`filter[A285078(n+1), A159684(#)]`
-/

namespace A276879.P7315610170473197727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A159684 (f1 j).toNat = 1) n)

end

end A276879.P7315610170473197727

namespace A276879

/-- `filter[A285078(n+1), A159684(#)]` -/
def P7315610170473197727.Spec : Prop :=
  ∀ n, P7315610170473197727.a n = A276879 (n + 1)

end A276879

/-! ## A276879.P10889742587337566522

`filter[A286666(n+1), A285076(#)]`
-/

namespace A276879.P10889742587337566522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A285076 (f1 j).toNat = 1) n)

end

end A276879.P10889742587337566522

namespace A276879

/-- `filter[A286666(n+1), A285076(#)]` -/
def P10889742587337566522.Spec : Prop :=
  ∀ n, P10889742587337566522.a n = A276879 (n + 1)

end A276879

/-!
# A276880: Sums-complement of the Beatty sequence for 1 + sqrt(3).

The programs for A276880, the canonical program `A276880.P16045375617083896368` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276880 has offset 1).

The definition of A276880 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1340 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276880.P16045375617083896368

`lt[A245222(comp[2*n+3]), A245222(n+1)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A276880

/-- `lt[A245222(comp[2*n+3]), A245222(n+1)]` -/
def P16045375617083896368.Spec : Prop :=
  ∀ n, (P16045375617083896368.a n : ℤ) = A276880 (n + 1)

theorem P16045375617083896368.correct : P16045375617083896368.Spec := by
  intro n
  simp only [A276880, Nat.add_sub_cancel]

end A276880

/-! ## A276880.P1461941732881047295

`A086520(3*n²+2)+n+n`
-/

namespace A276880.P1461941732881047295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086520 (3 * n ^ 2 + 2) + (n : ℤ) + (n : ℤ)

end

end A276880.P1461941732881047295

namespace A276880

/-- `A086520(3*n²+2)+n+n` -/
def P1461941732881047295.Spec : Prop :=
  ∀ n, P1461941732881047295.a n = A276880 (n + 1)

end A276880

/-! ## A276880.P14574750191756333529

`A073719(A190711(n+1))`
-/

namespace A276880.P14574750191756333529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073719 (A190711 (n + 1)).toNat

end

end A276880.P14574750191756333529

namespace A276880

/-- `A073719(A190711(n+1))` -/
def P14574750191756333529.Spec : Prop :=
  ∀ n, P14574750191756333529.a n = A276880 (n + 1)

end A276880

/-!
# A276881: Sums-complement of the Beatty sequence for 1 + sqrt(5).

The programs for A276881, the canonical program `A276881.P8882017378062890299` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276881 has offset 1).

The definition of A276881 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276881.P8882017378062890299

`or(1, floor(ϕ*n))+n`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276881

/-- `or(1, floor(ϕ*n))+n` -/
def P8882017378062890299.Spec : Prop :=
  ∀ n, P8882017378062890299.a n = A276881 (n + 1)

theorem P8882017378062890299.correct : P8882017378062890299.Spec := by
  intro n
  simp only [A276881, Nat.add_sub_cancel]

end A276881

/-! ## A276881.P8439676531709060698

`and(-2, floor(ϕ*n))+1+n`
-/

namespace A276881.P8439676531709060698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) ⌊Real.goldenRatio * (n : ℝ)⌋ + 1 + (n : ℤ)

end

end A276881.P8439676531709060698

namespace A276881

/-- `and(-2, floor(ϕ*n))+1+n` -/
def P8439676531709060698.Spec : Prop :=
  ∀ n, P8439676531709060698.a n = A276881 (n + 1)

/-- Found by the tactic `bitwise_constants`. -/
theorem P8439676531709060698.correct : P8439676531709060698.Spec := by
  sequence_tactic Tactics.bitwise_constants [A276881] [A276881.P8439676531709060698.a, A276881.P8882017378062890299.a] []

end A276881

/-! ## A276881.P15691255244040205708

`comp[ceil((and(1, n)+n)/ϕ)+n]`
-/

namespace A276881.P15691255244040205708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.land 1 n + n : ℝ) / Real.goldenRatio⌉ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276881.P15691255244040205708

namespace A276881

/-- `comp[ceil((and(1, n)+n)/ϕ)+n]` -/
def P15691255244040205708.Spec : Prop :=
  ∀ n, (P15691255244040205708.a n : ℤ) = A276881 (n + 1)

end A276881

/-! ## A276881.P2687967783224718749

`2*floor(ϕ*n/2)+1+n`
-/

namespace A276881.P2687967783224718749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊Real.goldenRatio * ((n : ℚ) / 2 : ℝ)⌋ + 1 + (n : ℤ)

end

end A276881.P2687967783224718749

namespace A276881

/-- `2*floor(ϕ*n/2)+1+n` -/
def P2687967783224718749.Spec : Prop :=
  ∀ n, P2687967783224718749.a n = A276881 (n + 1)

end A276881

/-! ## A276881.P17929013690451025832

`abs(comp[ceil(ϕ*n)]-floor(ϕ*n)%2)`
-/

namespace A276881.P17929013690451025832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (n : ℝ)⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - Int.tmod ⌊Real.goldenRatio * (n : ℝ)⌋ 2|

end

end A276881.P17929013690451025832

namespace A276881

/-- `abs(comp[ceil(ϕ*n)]-floor(ϕ*n)%2)` -/
def P17929013690451025832.Spec : Prop :=
  ∀ n, P17929013690451025832.a n = A276881 (n + 1)

end A276881

/-! ## A276881.P11024173427357861838

`record[A002251(n)+log2(gcd(2, n))]`
-/

namespace A276881.P11024173427357861838
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A002251 n : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276881.P11024173427357861838

namespace A276881

/-- `record[A002251(n)+log2(gcd(2, n))]` -/
def P11024173427357861838.Spec : Prop :=
  ∀ n, P11024173427357861838.a n = (A276881 (n + 1) : ℝ)

end A276881

/-! ## A276881.P3036226322335945300

`record[A019444(n+1)-n%2]`
-/

namespace A276881.P3036226322335945300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019444 (n + 1) - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276881.P3036226322335945300

namespace A276881

/-- `record[A019444(n+1)-n%2]` -/
def P3036226322335945300.Spec : Prop :=
  ∀ n, P3036226322335945300.a n = A276881 (n + 1)

end A276881

/-! ## A276881.P4263785446463641411

`record[A002251(n)+and(1, A020639(n+1))]`
-/

namespace A276881.P4263785446463641411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002251 n + Int.land 1 (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276881.P4263785446463641411

namespace A276881

/-- `record[A002251(n)+and(1, A020639(n+1))]` -/
def P4263785446463641411.Spec : Prop :=
  ∀ n, P4263785446463641411.a n = A276881 (n + 1)

end A276881

/-! ## A276881.P15783767729485657190

`record[gcd(3, A316340(n))+n]`
-/

namespace A276881.P15783767729485657190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A316340 n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276881.P15783767729485657190

namespace A276881

/-- `record[gcd(3, A316340(n))+n]` -/
def P15783767729485657190.Spec : Prop :=
  ∀ n, (P15783767729485657190.a n : ℤ) = A276881 (n + 1)

end A276881

/-! ## A276881.P7461156466095239301

`comp[and(2, A001962(n+1))+n]`
-/

namespace A276881.P7461156466095239301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A001962 (n + 1)) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276881.P7461156466095239301

namespace A276881

/-- `comp[and(2, A001962(n+1))+n]` -/
def P7461156466095239301.Spec : Prop :=
  ∀ n, (P7461156466095239301.a n : ℤ) = A276881 (n + 1)

end A276881

/-!
# A276882: Sums-complement of the Beatty sequence for 2 + sqrt(2).

The programs for A276882, the canonical program `A276882.P9277398402644586817` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276882 has offset 1).

The definition of A276882 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276882.P922280346919329359

`or(1, floor(n*sqrt(2)))+n`
-/

namespace A276882.P922280346919329359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋ + (n : ℤ)

end

end A276882.P922280346919329359

namespace A276882

/-- `or(1, floor(n*sqrt(2)))+n` -/
def P922280346919329359.Spec : Prop :=
  ∀ n, P922280346919329359.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P7678294258934293097

`1+2*floor(n/sqrt(2))+n`
-/

namespace A276882.P7678294258934293097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋ + (n : ℤ)

end

end A276882.P7678294258934293097

namespace A276882

/-- `1+2*floor(n/sqrt(2))+n` -/
def P7678294258934293097.Spec : Prop :=
  ∀ n, P7678294258934293097.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P9241474361182657036

`abs(or(1, -ceil(n*sqrt(2)))-n)`
-/

namespace A276882.P9241474361182657036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-⌈(n : ℝ) * Real.sqrt (2 : ℝ)⌉) - (n : ℤ)|

end

end A276882.P9241474361182657036

namespace A276882

/-- `abs(or(1, -ceil(n*sqrt(2)))-n)` -/
def P9241474361182657036.Spec : Prop :=
  ∀ n, P9241474361182657036.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P4639787699221433691

`floor(sqrt(2)*A083088(n))`
-/

namespace A276882.P4639787699221433691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (A083088 n : ℝ)⌋

end

end A276882.P4639787699221433691

namespace A276882

/-- `floor(sqrt(2)*A083088(n))` -/
def P4639787699221433691.Spec : Prop :=
  ∀ n, P4639787699221433691.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P9277398402644586817

`abs(1-(A099188(n)+n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276882

/-- `abs(1-(A099188(n)+n))` -/
def P9277398402644586817.Spec : Prop :=
  ∀ n, P9277398402644586817.a n = A276882 (n + 1)

theorem P9277398402644586817.correct : P9277398402644586817.Spec := by
  intro n
  simp only [A276882, Nat.add_sub_cancel]

end A276882

/-! ## A276882.P17346468878293539225

`abs(1-(2*A049474(n)+n))`
-/

namespace A276882.P17346468878293539225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * A049474 n + (n : ℤ))|

end

end A276882.P17346468878293539225

namespace A276882

/-- `abs(1-(2*A049474(n)+n))` -/
def P17346468878293539225.Spec : Prop :=
  ∀ n, P17346468878293539225.a n = A276882 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17346468878293539225.correct : P17346468878293539225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276882] [A276882.P17346468878293539225.a, A276882.P9277398402644586817.a] [A049474, A049474.P15997388566845969696.a, A099188, A099188.P7971677640823074041.a]

end A276882

/-! ## A276882.P17152562175081007361

`abs(1-comp[A188298(n+1)])`
-/

namespace A276882.P17152562175081007361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188298 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)|

end

end A276882.P17152562175081007361

namespace A276882

/-- `abs(1-comp[A188298(n+1)])` -/
def P17152562175081007361.Spec : Prop :=
  ∀ n, P17152562175081007361.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P7411774918602585177

`A258833(floor(n/sqrt(2))+n)`
-/

namespace A276882.P7411774918602585177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258833 (⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋ + (n : ℤ)).toNat

end

end A276882.P7411774918602585177

namespace A276882

/-- `A258833(floor(n/sqrt(2))+n)` -/
def P7411774918602585177.Spec : Prop :=
  ∀ n, P7411774918602585177.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P12307048105364890500

`A001951(A083088(n))`
-/

namespace A276882.P12307048105364890500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (A083088 n).toNat

end

end A276882.P12307048105364890500

namespace A276882

/-- `A001951(A083088(n))` -/
def P12307048105364890500.Spec : Prop :=
  ∀ n, P12307048105364890500.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P1190695473597071860

`eq[A060576(n), A188297(n+1)]`
-/

namespace A276882.P1190695473597071860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188297 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276882.P1190695473597071860

namespace A276882

/-- `eq[A060576(n), A188297(n+1)]` -/
def P1190695473597071860.Spec : Prop :=
  ∀ n, (P1190695473597071860.a n : ℤ) = A276882 (n + 1)

end A276882

/-! ## A276882.P10911273235123826717

`A049472(2*A083088(n))`
-/

namespace A276882.P10911273235123826717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049472 (2 * A083088 n).toNat

end

end A276882.P10911273235123826717

namespace A276882

/-- `A049472(2*A083088(n))` -/
def P10911273235123826717.Spec : Prop :=
  ∀ n, P10911273235123826717.a n = A276882 (n + 1)

end A276882

/-! ## A276882.P11786038773603637918

`A097508(A188319(n+1))`
-/

namespace A276882.P11786038773603637918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097508 (A188319 (n + 1)).toNat

end

end A276882.P11786038773603637918

namespace A276882

/-- `A097508(A188319(n+1))` -/
def P11786038773603637918.Spec : Prop :=
  ∀ n, P11786038773603637918.a n = A276882 (n + 1)

end A276882

/-!
# A276883: Sums-complement of the Beatty sequence for 2 + sqrt(3).

The programs for A276883, the canonical program `A276883.P10700655565831685016` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276883 has offset 1).

The definition of A276883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276883.P10700655565831685016

`∪[A080590(n+1), A180123(n+1)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276883

/-- `∪[A080590(n+1), A180123(n+1)]` -/
def P10700655565831685016.Spec : Prop :=
  ∀ n, (P10700655565831685016.a n : ℤ) = A276883 (n + 1)

theorem P10700655565831685016.correct : P10700655565831685016.Spec := by
  intro n
  simp only [A276883, Nat.add_sub_cancel]

end A276883

/-! ## A276883.P17628056177410306324

`record[n+3-2*A188076(n+2)]`
-/

namespace A276883.P17628056177410306324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - 2 * A188076 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276883.P17628056177410306324

namespace A276883

/-- `record[n+3-2*A188076(n+2)]` -/
def P17628056177410306324.Spec : Prop :=
  ∀ n, P17628056177410306324.a n = A276883 (n + 1)

end A276883

/-! ## A276883.P12025993750606447088

`eq[A060576(n), A188071(n+1)]`
-/

namespace A276883.P12025993750606447088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188071 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276883.P12025993750606447088

namespace A276883

/-- `eq[A060576(n), A188071(n+1)]` -/
def P12025993750606447088.Spec : Prop :=
  ∀ n, (P12025993750606447088.a n : ℤ) = A276883 (n + 1)

end A276883

/-! ## A276883.P16286060972748916104

`eq[0, A188076(A054088(n+1))]`
-/

namespace A276883.P16286060972748916104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A054088 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276883.P16286060972748916104

namespace A276883

/-- `eq[0, A188076(A054088(n+1))]` -/
def P16286060972748916104.Spec : Prop :=
  ∀ n, (P16286060972748916104.a n : ℤ) = A276883 (n + 1)

end A276883

/-! ## A276883.P14828684361344409342

`eq[A190669(n+1), A345676(n+1)]`
-/

namespace A276883.P14828684361344409342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190669 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276883.P14828684361344409342

namespace A276883

/-- `eq[A190669(n+1), A345676(n+1)]` -/
def P14828684361344409342.Spec : Prop :=
  ∀ n, (P14828684361344409342.a n : ℤ) = A276883 (n + 1)

end A276883

/-!
# A276884: Sums-complement of the Beatty sequence for 2 + sqrt(5).

The programs for A276884, the canonical program `A276884.P10229631325416611931` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276884 has offset 1).

The definition of A276884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276884.P6829820902859575347

`2*floor(n/sqrt(5))+1+n`
-/

namespace A276884.P6829820902859575347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(n : ℝ) / Real.sqrt (5 : ℝ)⌋ + 1 + (n : ℤ)

end

end A276884.P6829820902859575347

namespace A276884

/-- `2*floor(n/sqrt(5))+1+n` -/
def P6829820902859575347.Spec : Prop :=
  ∀ n, P6829820902859575347.a n = A276884 (n + 1)

end A276884

/-! ## A276884.P10229631325416611931

`abs(1-A188190(1+n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276884

/-- `abs(1-A188190(1+n))` -/
def P10229631325416611931.Spec : Prop :=
  ∀ n, P10229631325416611931.a n = A276884 (n + 1)

theorem P10229631325416611931.correct : P10229631325416611931.Spec := by
  intro n
  simp only [A276884, Nat.add_sub_cancel]

end A276884

/-! ## A276884.P14403599553177945798

`comp[A188191(n+1)-1]`
-/

namespace A276884.P14403599553177945798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188191 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276884.P14403599553177945798

namespace A276884

/-- `comp[A188191(n+1)-1]` -/
def P14403599553177945798.Spec : Prop :=
  ∀ n, (P14403599553177945798.a n : ℤ) = A276884 (n + 1)

end A276884

/-! ## A276884.P5404132639551462245

`∩[A188188(n+1), A188222(n+1)]`
-/

namespace A276884.P5404132639551462245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276884.P5404132639551462245

namespace A276884

/-- `∩[A188188(n+1), A188222(n+1)]` -/
def P5404132639551462245.Spec : Prop :=
  ∀ n, (P5404132639551462245.a n : ℤ) = A276884 (n + 1)

end A276884

/-! ## A276884.P8034655946164223389

`eq[0, A188189(n+1)]`
-/

namespace A276884.P8034655946164223389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188189 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276884.P8034655946164223389

namespace A276884

/-- `eq[0, A188189(n+1)]` -/
def P8034655946164223389.Spec : Prop :=
  ∀ n, (P8034655946164223389.a n : ℤ) = A276884 (n + 1)

end A276884

/-! ## A276884.P214521886952071994

`A023443(A188190(n+1))`
-/

namespace A276884.P214521886952071994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A188190 (n + 1)).toNat

end

end A276884.P214521886952071994

namespace A276884

/-- `A023443(A188190(n+1))` -/
def P214521886952071994.Spec : Prop :=
  ∀ n, P214521886952071994.a n = A276884 (n + 1)

end A276884

/-! ## A276884.P13859212533792484778

`record[n+1-A356749(2*n)]`
-/

namespace A276884.P13859212533792484778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A356749 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276884.P13859212533792484778

namespace A276884

/-- `record[n+1-A356749(2*n)]` -/
def P13859212533792484778.Spec : Prop :=
  ∀ n, P13859212533792484778.a n = A276884 (n + 1)

end A276884

/-! ## A276884.P4819274973376100952

`record[A028242(A002251(n))]`
-/

namespace A276884.P4819274973376100952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A002251 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276884.P4819274973376100952

namespace A276884

/-- `record[A028242(A002251(n))]` -/
def P4819274973376100952.Spec : Prop :=
  ∀ n, P4819274973376100952.a n = A276884 (n + 1)

end A276884

/-! ## A276884.P10134864048527599615

`comp[n*A188014(2*(n+1))]`
-/

namespace A276884.P10134864048527599615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A188014 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276884.P10134864048527599615

namespace A276884

/-- `comp[n*A188014(2*(n+1))]` -/
def P10134864048527599615.Spec : Prop :=
  ∀ n, (P10134864048527599615.a n : ℤ) = A276884 (n + 1)

end A276884

/-! ## A276884.P5015677095356532033

`A194509(A276871(n+1))`
-/

namespace A276884.P5015677095356532033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194509 (A276871 (n + 1)).toNat

end

end A276884.P5015677095356532033

namespace A276884

/-- `A194509(A276871(n+1))` -/
def P5015677095356532033.Spec : Prop :=
  ∀ n, P5015677095356532033.a n = A276884 (n + 1)

end A276884

/-!
# A276885: Sums-complement of the Beatty sequence for 1 + phi.

The programs for A276885, the canonical program `A276885.P994545349588383328` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276885 has offset 1).

The definition of A276885 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276885.P10014093626516592343

`floor(ϕ*comp[ceil(ϕ*n)])`
-/

namespace A276885.P10014093626516592343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (n : ℝ)⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℝ)⌋

end

end A276885.P10014093626516592343

namespace A276885

/-- `floor(ϕ*comp[ceil(ϕ*n)])` -/
def P10014093626516592343.Spec : Prop :=
  ∀ n, P10014093626516592343.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P3421899866210659061

`fp[ceil(n/ϕ)/ϕ²]`
-/

namespace A276885.P3421899866210659061
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (⌈(n : ℝ) / Real.goldenRatio⌉ : ℝ) / Real.goldenRatio ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A276885.P3421899866210659061

namespace A276885

/-- `fp[ceil(n/ϕ)/ϕ²]` -/
def P3421899866210659061.Spec : Prop :=
  ∀ n, (P3421899866210659061.a n : ℤ) = A276885 (n + 1)

end A276885

/-! ## A276885.P8463642578726024362

`or(1, floor(2*ϕ*n))+n`
-/

namespace A276885.P8463642578726024362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊2 * (Real.goldenRatio * (n : ℝ))⌋ + (n : ℤ)

end

end A276885.P8463642578726024362

namespace A276885

/-- `or(1, floor(2*ϕ*n))+n` -/
def P8463642578726024362.Spec : Prop :=
  ∀ n, P8463642578726024362.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P10471416151115170861

`xor(1, 2*floor(ϕ*n))+n`
-/

namespace A276885.P10471416151115170861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * ⌊Real.goldenRatio * (n : ℝ)⌋) + (n : ℤ)

end

end A276885.P10471416151115170861

namespace A276885

/-- `xor(1, 2*floor(ϕ*n))+n` -/
def P10471416151115170861.Spec : Prop :=
  ∀ n, P10471416151115170861.a n = A276885 (n + 1)

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P10471416151115170861.correct : P10471416151115170861.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A276885] [A276885.P10471416151115170861.a, A276885.P994545349588383328.a] [A130568, A130568.P15557830323958427983.a]

end A276885

/-! ## A276885.P12593950994295322936

`2*floor(ϕ*n)-xor(n, -1)`
-/

namespace A276885.P12593950994295322936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊Real.goldenRatio * (n : ℝ)⌋ - Int.xor (n : ℤ) (-1)

end

end A276885.P12593950994295322936

namespace A276885

/-- `2*floor(ϕ*n)-xor(n, -1)` -/
def P12593950994295322936.Spec : Prop :=
  ∀ n, P12593950994295322936.a n = A276885 (n + 1)

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P12593950994295322936.correct : P12593950994295322936.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A276885] [A276885.P12593950994295322936.a, A276885.P994545349588383328.a] [A130568, A130568.P15557830323958427983.a]

end A276885

/-! ## A276885.P2967965849344408773

`∑[2*runs[ceil(n/ϕ²)]-1]`
-/

namespace A276885.P2967965849344408773
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio ^ 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276885.P2967965849344408773

namespace A276885

/-- `∑[2*runs[ceil(n/ϕ²)]-1]` -/
def P2967965849344408773.Spec : Prop :=
  ∀ n, P2967965849344408773.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P131042284617409963

`∩[floor(ϕ*n)+1, floor(ϕ*n)]`
-/

namespace A276885.P131042284617409963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋ + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276885.P131042284617409963

namespace A276885

/-- `∩[floor(ϕ*n)+1, floor(ϕ*n)]` -/
def P131042284617409963.Spec : Prop :=
  ∀ n, (P131042284617409963.a n : ℤ) = A276885 (n + 1)

end A276885

/-! ## A276885.P3606426224696537692

`lcm(2, 2*floor(ϕ*n))+1+n`
-/

namespace A276885.P3606426224696537692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (2 * ⌊Real.goldenRatio * (n : ℝ)⌋) + 1 + n

end

end A276885.P3606426224696537692

namespace A276885

/-- `lcm(2, 2*floor(ϕ*n))+1+n` -/
def P3606426224696537692.Spec : Prop :=
  ∀ n, (P3606426224696537692.a n : ℤ) = A276885 (n + 1)

end A276885

/-! ## A276885.P12026911922788596987

`C(n+1, n)+2*floor(ϕ*n)`
-/

namespace A276885.P12026911922788596987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) n : ℤ) + 2 * ⌊Real.goldenRatio * (n : ℝ)⌋

end

end A276885.P12026911922788596987

namespace A276885

/-- `C(n+1, n)+2*floor(ϕ*n)` -/
def P12026911922788596987.Spec : Prop :=
  ∀ n, P12026911922788596987.a n = A276885 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12026911922788596987.correct : P12026911922788596987.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A276885] [A276885.P12026911922788596987.a, A276885.P994545349588383328.a] [A130568, A130568.P15557830323958427983.a]

end A276885

/-! ## A276885.P4944247790345394089

`2*floor(cot(acot(n)/ϕ))+n+1`
-/

namespace A276885.P4944247790345394089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊Real.cot (SequenceMachineLib.acot (n : ℝ) / Real.goldenRatio)⌋ + (n + 1 : ℤ)

end

end A276885.P4944247790345394089

namespace A276885

/-- `2*floor(cot(acot(n)/ϕ))+n+1` -/
def P4944247790345394089.Spec : Prop :=
  ∀ n, P4944247790345394089.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P7330332430468279292

`record[gcd(floor(ϕ*(n+1)), ceil(ϕ*n))]`
-/

namespace A276885.P7330332430468279292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ ⌈Real.goldenRatio * (n : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276885.P7330332430468279292

namespace A276885

/-- `record[gcd(floor(ϕ*(n+1)), ceil(ϕ*n))]` -/
def P7330332430468279292.Spec : Prop :=
  ∀ n, (P7330332430468279292.a n : ℤ) = A276885 (n + 1)

end A276885

/-! ## A276885.P14394174217026905400

`A047924(n)-2`
-/

namespace A276885.P14394174217026905400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047924 n - 2

end

end A276885.P14394174217026905400

namespace A276885

/-- `A047924(n)-2` -/
def P14394174217026905400.Spec : Prop :=
  ∀ n, P14394174217026905400.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P994545349588383328

`A130568(n)+n`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276885

/-- `A130568(n)+n` -/
def P994545349588383328.Spec : Prop :=
  ∀ n, P994545349588383328.a n = A276885 (n + 1)

theorem P994545349588383328.correct : P994545349588383328.Spec := by
  intro n
  simp only [A276885, Nat.add_sub_cancel]

end A276885

/-! ## A276885.P13228971497688719225

`A188434(n+1)-1`
-/

namespace A276885.P13228971497688719225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188434 (n + 1) - 1

end

end A276885.P13228971497688719225

namespace A276885

/-- `A188434(n+1)-1` -/
def P13228971497688719225.Spec : Prop :=
  ∀ n, P13228971497688719225.a n = A276885 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13228971497688719225.correct : P13228971497688719225.Spec := by
  sequence_tactic Tactics.unfold_references [A276885] [A276885.P13228971497688719225.a, A276885.P994545349588383328.a] [A130568, A130568.P15557830323958427983.a, A188434, A188434.P14872401721499474557.a] {features := []}

end A276885

/-! ## A276885.P286690611685881296

`A284621(n+1)-n`
-/

namespace A276885.P286690611685881296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284621 (n + 1) - (n : ℤ)

end

end A276885.P286690611685881296

namespace A276885

/-- `A284621(n+1)-n` -/
def P286690611685881296.Spec : Prop :=
  ∀ n, P286690611685881296.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P9571197269686728172

`A288709(n+1)-(n+2)`
-/

namespace A276885.P9571197269686728172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288709 (n + 1) - (n + 2 : ℤ)

end

end A276885.P9571197269686728172

namespace A276885

/-- `A288709(n+1)-(n+2)` -/
def P9571197269686728172.Spec : Prop :=
  ∀ n, P9571197269686728172.a n = A276885 (n + 1)

end A276885

/-! ## A276885.P8817600016536588580

`2*A066096(n)+n+1`
-/

namespace A276885.P8817600016536588580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066096 n + (n + 1 : ℤ)

end

end A276885.P8817600016536588580

namespace A276885

/-- `2*A066096(n)+n+1` -/
def P8817600016536588580.Spec : Prop :=
  ∀ n, P8817600016536588580.a n = A276885 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8817600016536588580.correct : P8817600016536588580.Spec := by
  sequence_tactic Tactics.unfold_references [A276885] [A276885.P8817600016536588580.a, A276885.P994545349588383328.a] [A066096, A066096.P2651506377198414293.a, A130568, A130568.P15557830323958427983.a, A026351, A026351.P16838321733923579855.a] {features := []}

end A276885

/-! ## A276885.P5736471021636458336

`A276886(n+1)+2*n`
-/

namespace A276885.P5736471021636458336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276886 (n + 1) + (2 * n : ℤ)

end

end A276885.P5736471021636458336

namespace A276885

/-- `A276886(n+1)+2*n` -/
def P5736471021636458336.Spec : Prop :=
  ∀ n, P5736471021636458336.a n = A276885 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5736471021636458336.correct : P5736471021636458336.Spec := by
  sequence_tactic Tactics.unfold_references [A276885] [A276885.P5736471021636458336.a, A276885.P994545349588383328.a] [A130568, A130568.P15557830323958427983.a, A276886, A276886.P1510064001789446143.a] {features := []}

end A276885

/-! ## A276885.P12042387949474255110

`2*A026352(n)-(n+1)`
-/

namespace A276885.P12042387949474255110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026352 n - (n + 1 : ℤ)

end

end A276885.P12042387949474255110

namespace A276885

/-- `2*A026352(n)-(n+1)` -/
def P12042387949474255110.Spec : Prop :=
  ∀ n, P12042387949474255110.a n = A276885 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12042387949474255110.correct : P12042387949474255110.Spec := by
  sequence_tactic Tactics.unfold_references [A276885] [A276885.P12042387949474255110.a, A276885.P994545349588383328.a] [A026352, A026352.P12148226438592254033.a, A130568, A130568.P15557830323958427983.a] {features := []}

end A276885

/-!
# A276886: Sums-complement of the Beatty sequence for 2 + phi.

The programs for A276886, the canonical program `A276886.P1510064001789446143` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276886 has offset 1).

The definition of A276886 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276886.P1510064001789446143

`2*floor(n*ϕ)-(n+1)+2`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276886

/-- `2*floor(n*ϕ)-(n+1)+2` -/
def P1510064001789446143.Spec : Prop :=
  ∀ n, P1510064001789446143.a n = A276886 (n + 1)

theorem P1510064001789446143.correct : P1510064001789446143.Spec := by
  intro n
  simp only [A276886, Nat.add_sub_cancel]

end A276886

/-! ## A276886.P4187306052334598935

`∑[or(1, runs[ceil(n/ϕ)])]`
-/

namespace A276886.P4187306052334598935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P4187306052334598935

namespace A276886

/-- `∑[or(1, runs[ceil(n/ϕ)])]` -/
def P4187306052334598935.Spec : Prop :=
  ∀ n, (P4187306052334598935.a n : ℤ) = A276886 (n + 1)

end A276886

/-! ## A276886.P16753476521598567157

`∑[gcd(3, runs[ceil(n/ϕ²)])]`
-/

namespace A276886.P16753476521598567157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio ^ 2⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P16753476521598567157

namespace A276886

/-- `∑[gcd(3, runs[ceil(n/ϕ²)])]` -/
def P16753476521598567157.Spec : Prop :=
  ∀ n, (P16753476521598567157.a n : ℤ) = A276886 (n + 1)

end A276886

/-! ## A276886.P4767435790684902450

`∑[2*runs[ceil(n/ϕ)]-1]`
-/

namespace A276886.P4767435790684902450
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P4767435790684902450

namespace A276886

/-- `∑[2*runs[ceil(n/ϕ)]-1]` -/
def P4767435790684902450.Spec : Prop :=
  ∀ n, P4767435790684902450.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P16480865423362066697

`∑[2^runs[ceil(n/ϕ)]-1]`
-/

namespace A276886.P16480865423362066697
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P16480865423362066697

namespace A276886

/-- `∑[2^runs[ceil(n/ϕ)]-1]` -/
def P16480865423362066697.Spec : Prop :=
  ∀ n, P16480865423362066697.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P3921450319749866505

`∑[3%(2*runs[ceil(n/ϕ)])]`
-/

namespace A276886.P3921450319749866505
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 % (2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P3921450319749866505

namespace A276886

/-- `∑[3%(2*runs[ceil(n/ϕ)])]` -/
def P3921450319749866505.Spec : Prop :=
  ∀ n, (P3921450319749866505.a n : ℤ) = A276886 (n + 1)

end A276886

/-! ## A276886.P16271008934428651764

`∑[C(runs[ceil(n/ϕ)]+1, 2)]`
-/

namespace A276886.P16271008934428651764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P16271008934428651764

namespace A276886

/-- `∑[C(runs[ceil(n/ϕ)]+1, 2)]` -/
def P16271008934428651764.Spec : Prop :=
  ∀ n, (P16271008934428651764.a n : ℤ) = A276886 (n + 1)

end A276886

/-! ## A276886.P9350466462323555237

`∑[and(2, runs[ceil(n/ϕ)])+1]`
-/

namespace A276886.P9350466462323555237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276886.P9350466462323555237

namespace A276886

/-- `∑[and(2, runs[ceil(n/ϕ)])+1]` -/
def P9350466462323555237.Spec : Prop :=
  ∀ n, (P9350466462323555237.a n : ℤ) = A276886 (n + 1)

end A276886

/-! ## A276886.P16654090298226624094

`abs(or(1, floor(2*ϕ*n))-n)`
-/

namespace A276886.P16654090298226624094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 ⌊2 * (Real.goldenRatio * (n : ℝ))⌋ - (n : ℤ)|

end

end A276886.P16654090298226624094

namespace A276886

/-- `abs(or(1, floor(2*ϕ*n))-n)` -/
def P16654090298226624094.Spec : Prop :=
  ∀ n, P16654090298226624094.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P2334560862926463004

`abs(xor(1, 2*floor(ϕ*n))-n)`
-/

namespace A276886.P2334560862926463004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 (2 * ⌊Real.goldenRatio * (n : ℝ)⌋) - (n : ℤ)|

end

end A276886.P2334560862926463004

namespace A276886

/-- `abs(xor(1, 2*floor(ϕ*n))-n)` -/
def P2334560862926463004.Spec : Prop :=
  ∀ n, P2334560862926463004.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P1468950101382371624

`fp[a(n-2)+ϕ]+n-1` with `a(0)=0, a(1)=0`
-/

namespace A276886.P1468950101382371624
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + Real.goldenRatio

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ) + ((n : ℤ) - 1)

end

end A276886.P1468950101382371624

namespace A276886

/-- `fp[a(n-2)+ϕ]+n-1` -/
def P1468950101382371624.Spec : Prop :=
  ∀ n, P1468950101382371624.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P5926044023626816388

`A288709(n+1)%A016789(n)`
-/

namespace A276886.P5926044023626816388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288709 (n + 1)) (A016789 n)

end

end A276886.P5926044023626816388

namespace A276886

/-- `A288709(n+1)%A016789(n)` -/
def P5926044023626816388.Spec : Prop :=
  ∀ n, P5926044023626816388.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P16987068258110988832

`A288713(n+1)%A016789(n)`
-/

namespace A276886.P16987068258110988832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288713 (n + 1)) (A016789 n)

end

end A276886.P16987068258110988832

namespace A276886

/-- `A288713(n+1)%A016789(n)` -/
def P16987068258110988832.Spec : Prop :=
  ∀ n, P16987068258110988832.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P4829683736718788904

`A249115(A026351(n))`
-/

namespace A276886.P4829683736718788904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249115 (A026351 n).toNat

end

end A276886.P4829683736718788904

namespace A276886

/-- `A249115(A026351(n))` -/
def P4829683736718788904.Spec : Prop :=
  ∀ n, P4829683736718788904.a n = A276886 (n + 1)

end A276886

/-! ## A276886.P103618252569192962

`A005206(A276885(n+1)-A005206(n))`
-/

namespace A276886.P103618252569192962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A276885 (n + 1) - A005206 n).toNat

end

end A276886.P103618252569192962

namespace A276886

/-- `A005206(A276885(n+1)-A005206(n))` -/
def P103618252569192962.Spec : Prop :=
  ∀ n, P103618252569192962.a n = A276886 (n + 1)

end A276886

/-!
# A276887: Sums-complement of the Beatty sequence for 3 + tau.

The programs for A276887, the canonical program `A276887.P16311140463853326077` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276887 has offset 1).

The definition of A276887 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276887.P10093430112206816375

`or(1, floor(n*(3-sqrt(5))))+n`
-/

namespace A276887.P10093430112206816375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(n : ℝ) * (3 - Real.sqrt (5 : ℝ))⌋ + (n : ℤ)

end

end A276887.P10093430112206816375

namespace A276887

/-- `or(1, floor(n*(3-sqrt(5))))+n` -/
def P10093430112206816375.Spec : Prop :=
  ∀ n, P10093430112206816375.a n = A276887 (n + 1)

end A276887

/-! ## A276887.P1000315517914823935

`2*floor(n/ϕ²)+1+n`
-/

namespace A276887.P1000315517914823935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(n : ℝ) / Real.goldenRatio ^ 2⌋ + 1 + (n : ℤ)

end

end A276887.P1000315517914823935

namespace A276887

/-- `2*floor(n/ϕ²)+1+n` -/
def P1000315517914823935.Spec : Prop :=
  ∀ n, P1000315517914823935.a n = A276887 (n + 1)

end A276887

/-! ## A276887.P9582336530877482757

`(7*n+3)%(floor(n*ϕ²)+2)`
-/

namespace A276887.P9582336530877482757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (7 * n + 3 : ℤ) (⌊(n : ℝ) * Real.goldenRatio ^ 2⌋ + 2)

end

end A276887.P9582336530877482757

namespace A276887

/-- `(7*n+3)%(floor(n*ϕ²)+2)` -/
def P9582336530877482757.Spec : Prop :=
  ∀ n, P9582336530877482757.a n = A276887 (n + 1)

end A276887

/-! ## A276887.P5593504197917220008

`comp[ceil(ϕ*∑[ϕ-a(n-1)])+n]` with `a(0)=0`
-/

namespace A276887.P5593504197917220008
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0] fun n f2 =>
  Real.goldenRatio - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (∑ j ∈ Finset.range (n + 1), f2 j)⌉ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276887.P5593504197917220008

namespace A276887

/-- `comp[ceil(ϕ*∑[ϕ-a(n-1)])+n]` -/
def P5593504197917220008.Spec : Prop :=
  ∀ n, (P5593504197917220008.a n : ℤ) = A276887 (n + 1)

end A276887

/-! ## A276887.P12668540166243125427

`∑[gcd(3, A083368(n+1)!)]`
-/

namespace A276887.P12668540166243125427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (Nat.factorial (A083368 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276887.P12668540166243125427

namespace A276887

/-- `∑[gcd(3, A083368(n+1)!)]` -/
def P12668540166243125427.Spec : Prop :=
  ∀ n, (P12668540166243125427.a n : ℤ) = A276887 (n + 1)

end A276887

/-! ## A276887.P1601527644252773199

`∑[3%Δ[A247648(n+1)]]`
-/

namespace A276887.P1601527644252773199
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247648 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276887.P1601527644252773199

namespace A276887

/-- `∑[3%Δ[A247648(n+1)]]` -/
def P1601527644252773199.Spec : Prop :=
  ∀ n, P1601527644252773199.a n = A276887 (n + 1)

end A276887

/-! ## A276887.P16311140463853326077

`abs(6*n+2-A047924(n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276887

/-- `abs(6*n+2-A047924(n))` -/
def P16311140463853326077.Spec : Prop :=
  ∀ n, P16311140463853326077.a n = A276887 (n + 1)

theorem P16311140463853326077.correct : P16311140463853326077.Spec := by
  intro n
  simp only [A276887, Nat.add_sub_cancel]

end A276887

/-! ## A276887.P4288351400597299978

`∑[2*char[A001950(n+1)+1]+1]`
-/

namespace A276887.P4288351400597299978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276887.P4288351400597299978

namespace A276887

/-- `∑[2*char[A001950(n+1)+1]+1]` -/
def P4288351400597299978.Spec : Prop :=
  ∀ n, (P4288351400597299978.a n : ℤ) = A276887 (n + 1)

end A276887

/-!
# A276888: Sums-complement of the Beatty sequence for 2 + sqrt(1/2).

The programs for A276888, the canonical program `A276888.P17144007933406878692` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276888 has offset 1).

The definition of A276888 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276888.P17144007933406878692

`or(1, floor(n*sqrt(8)))+n`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276888

/-- `or(1, floor(n*sqrt(8)))+n` -/
def P17144007933406878692.Spec : Prop :=
  ∀ n, P17144007933406878692.a n = A276888 (n + 1)

theorem P17144007933406878692.correct : P17144007933406878692.Spec := by
  intro n
  simp only [A276888, Nat.add_sub_cancel]

end A276888

/-! ## A276888.P13698143571114060686

`1+2*floor(n*sqrt(2))+n`
-/

namespace A276888.P13698143571114060686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋ + (n : ℤ)

end

end A276888.P13698143571114060686

namespace A276888

/-- `1+2*floor(n*sqrt(2))+n` -/
def P13698143571114060686.Spec : Prop :=
  ∀ n, P13698143571114060686.a n = A276888 (n + 1)

end A276888

/-! ## A276888.P11070015058246748997

`2*(A001951(n)+(n+1)/2)`
-/

namespace A276888.P11070015058246748997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A001951 n : ℚ) + (n + 1 : ℚ) / 2)

end

end A276888.P11070015058246748997

namespace A276888

/-- `2*(A001951(n)+(n+1)/2)` -/
def P11070015058246748997.Spec : Prop :=
  ∀ n, P11070015058246748997.a n = (A276888 (n + 1) : ℚ)

end A276888

/-! ## A276888.P1604566690030917604

`abs(A099188(2*n)-1+n)`
-/

namespace A276888.P1604566690030917604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A099188 (2 * n) - 1 + (n : ℤ)|

end

end A276888.P1604566690030917604

namespace A276888

/-- `abs(A099188(2*n)-1+n)` -/
def P1604566690030917604.Spec : Prop :=
  ∀ n, P1604566690030917604.a n = A276888 (n + 1)

end A276888

/-! ## A276888.P4244389987889509501

`A189382(floor(n*sqrt(2))+n+1)`
-/

namespace A276888.P4244389987889509501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189382 (⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋ + (n + 1 : ℤ)).toNat

end

end A276888.P4244389987889509501

namespace A276888

/-- `A189382(floor(n*sqrt(2))+n+1)` -/
def P4244389987889509501.Spec : Prop :=
  ∀ n, P4244389987889509501.a n = A276888 (n + 1)

end A276888

/-!
# A276890: Number A(n,k) of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most k elements; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A276890, there is no canonical definition to state claims against.
-/

/-! ## A276890.P7584964162131141960

`A276921(n)-A151670(A057372(n+1))`
-/

namespace A276890.P7584964162131141960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276921 n - A151670 (A057372 (n + 1)).toNat

end

end A276890.P7584964162131141960

/-! ## A276890.P8066047328483320082

`A108611(A294212(n))+A003056(A294212(n))`
-/

namespace A276890.P8066047328483320082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (A294212 n).toNat + A003056 (A294212 n).toNat

end

end A276890.P8066047328483320082

/-! ## A276890.P13172540349343249099

`A247504(n)-A108611(A267479(n))`
-/

namespace A276890.P13172540349343249099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247504 n - A108611 (A267479 n).toNat

end

end A276890.P13172540349343249099

/-! ## A276890.P15791383405295092903

`row(A294849(row(A384690(n))))`
-/

namespace A276890.P15791383405295092903
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A294849 (SequenceMachineLib.triRow (A384690 n).toNat)).toNat

end

end A276890.P15791383405295092903

/-! ## A276890.P10562324504751852203

`A330957(A381603(n))`
-/

namespace A276890.P10562324504751852203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330957 (A381603 n).toNat

end

end A276890.P10562324504751852203

/-!
# A276891: Number T(n,k) of ordered set partitions of [n] where k is minimal such that for each block b the smallest integer interval containing b has at most k elements; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A276891, there is no canonical definition to state claims against.
-/

/-! ## A276891.P12954038257152652468

`A055642(A283286(n))*A084938(n)`
-/

namespace A276891.P12954038257152652468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A283286 n).toNat * A084938 n

end

end A276891.P12954038257152652468

/-! ## A276891.P3029269262823043566

`A331958(A268438(n))`
-/

namespace A276891.P3029269262823043566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331958 (A268438 n).toNat

end

end A276891.P3029269262823043566

/-! ## A276891.P14199454592753836569

`A122538(n)+A025457(A001333(n))`
-/

namespace A276891.P14199454592753836569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122538 n + A025457 (A001333 n).toNat

end

end A276891.P14199454592753836569

/-! ## A276891.P16419468534620692218

`A038500(A077802(n))*A090238(n)`
-/

namespace A276891.P16419468534620692218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (A077802 n).toNat * A090238 n

end

end A276891.P16419468534620692218

/-! ## A276891.P10990649822083760288

`A039997(A153893(n))*A084938(n)`
-/

namespace A276891.P10990649822083760288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039997 (A153893 n).toNat * A084938 n

end

end A276891.P10990649822083760288

/-!
# A276892: Number of ordered set partitions of [2n] where k=n is minimal such that for each block b the smallest integer interval containing b has at most k elements.

The programs for A276892, there is no canonical definition to state claims against.
-/

/-! ## A276892.P7018006700887315681

`A276891(C(2*n+1, 2)+n)`
-/

namespace A276892.P7018006700887315681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276891 (Nat.choose (2 * n + 1) 2 + n)

end

end A276892.P7018006700887315681

/-! ## A276892.P6668026745483439857

`A276891(∑[4*n])`
-/

namespace A276892.P6668026745483439857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276891 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A276892.P6668026745483439857

/-! ## A276892.P17499405548563694281

`record[A276891(Δ[A228706(n)])]`
-/

namespace A276892.P17499405548563694281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228706 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276891 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276892.P17499405548563694281

/-!
# A276893: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most three elements.

The programs for A276893, there is no canonical definition to state claims against.
-/

/-! ## A276893.P10845178067782521074

`A276890(∑[n+4]+2)`
-/

namespace A276893.P10845178067782521074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A276893.P10845178067782521074

/-! ## A276893.P11935789442359129060

`A224985(A191828(n))`
-/

namespace A276893.P11935789442359129060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224985 (A191828 n).toNat

end

end A276893.P11935789442359129060

/-!
# A276894: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most four elements.

The programs for A276894, there is no canonical definition to state claims against.
-/

/-! ## A276894.P2700274798902139422

`A276890(∑[n+5]+5)`
-/

namespace A276894.P2700274798902139422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A276894.P2700274798902139422

/-! ## A276894.P13209461152561431352

`A062491(A062460(n+2))`
-/

namespace A276894.P13209461152561431352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062491 (A062460 (n + 2)).toNat

end

end A276894.P13209461152561431352

/-!
# A276895: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most five elements.

The programs for A276895, there is no canonical definition to state claims against.
-/

/-! ## A276895.P5394832746442115693

`A276890(eq[5, A025581(n)])`
-/

namespace A276895.P5394832746442115693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A276895.P5394832746442115693

/-!
# A276896: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most six elements.

The programs for A276896, there is no canonical definition to state claims against.
-/

/-! ## A276896.P16415161343171513537

`A276890(eq[6, A025581(n)])`
-/

namespace A276896.P16415161343171513537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A276896.P16415161343171513537

/-!
# A276897: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most seven elements.

The programs for A276897, there is no canonical definition to state claims against.
-/

/-! ## A276897.P15862662689285920642

`A276890(A155212(n+4))`
-/

namespace A276897.P15862662689285920642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (A155212 (n + 4)).toNat

end

end A276897.P15862662689285920642

/-!
# A276898: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most eight elements.

The programs for A276898, there is no canonical definition to state claims against.
-/

/-! ## A276898.P17697140476448875343

`A276890(eq[8, A025581(n)])`
-/

namespace A276898.P17697140476448875343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A276898.P17697140476448875343

/-!
# A276899: Number of ordered set partitions of [n] such that for each block b the smallest integer interval containing b has at most nine elements.

The programs for A276899, there is no canonical definition to state claims against.
-/

/-! ## A276899.P10937140259112605551

`A276890(eq[9, A025581(n)])`
-/

namespace A276899.P10937140259112605551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276890 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A276899.P10937140259112605551

