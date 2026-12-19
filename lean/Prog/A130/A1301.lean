import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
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
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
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
import Seq.B000.C048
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
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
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
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A130100: Perfect powers m^e such that m+e is prime, e>1.

The programs for A130100, there is no canonical definition to state claims against.
-/

/-! ## A130100.P10153451690608518815

`∩[A001597(n+1), A130099(n+1)]`
-/

namespace A130100.P10153451690608518815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130100.P10153451690608518815

/-! ## A130100.P10021326765952409501

`∩[A060462(n+1), A130099(n+1)]`
-/

namespace A130100.P10021326765952409501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130100.P10021326765952409501

/-! ## A130100.P7640472971384744188

`∩[A130099(n+1), A166460(n+1)]`
-/

namespace A130100.P7640472971384744188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166460 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130100.P7640472971384744188

/-! ## A130100.P4798055582462470000

`filter[A130099(n+1), A075802(#)]`
-/

namespace A130100.P4798055582462470000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A130100.P4798055582462470000

/-!
# A130101: Primes prime(k) such that 10*prime(k) + prime(k+1) is not prime.

The programs for A130101, there is no canonical definition to state claims against.
-/

/-! ## A130101.P7495582638246496292

`record[A123252(A005097(n+1)-A094076(n+1))]`
-/

namespace A130101.P7495582638246496292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123252 (A005097 (n + 1) - A094076 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130101.P7495582638246496292

/-! ## A130101.P5779339290850636273

`A065091(lt[A139758(n+1), A047924(n)])`
-/

namespace A130101.P5779339290850636273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A130101.P5779339290850636273

/-! ## A130101.P17630970434327121933

`A230775(A051743(n+2))`
-/

namespace A130101.P17630970434327121933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230775 (A051743 (n + 2)).toNat

end

end A130101.P17630970434327121933

/-! ## A130101.P11369277832784281176

`p?[comp[∑[A177864(3*n+4)]]]`
-/

namespace A130101.P11369277832784281176
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177864 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A130101.P11369277832784281176

/-!
# A130102: E.g.f.: (e^x - x)^2.

The programs for A130102, the canonical program `A130102.P11569579110140897867` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130102 has offset 0).

The definition of A130102 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130102.P11569579110140897867

`∑{#}[n, C(n, #)*A060576(#)*A060576(n-#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130102

/-- `∑{#}[n, C(n, #)*A060576(#)*A060576(n-#)]` -/
def P11569579110140897867.Spec : Prop :=
  ∀ n, P11569579110140897867.a n = A130102 n

theorem P11569579110140897867.correct : P11569579110140897867.Spec := by
  intro n
  simp only [A130102]

end A130102

/-! ## A130102.P12697466543698061106

`2*(a(n-1)-2+n)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A130102.P12697466543698061106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2] fun n a =>
  2 * (a (n - 1) - 2 + (n : ℤ))

end

end A130102.P12697466543698061106

namespace A130102

/-- `2*(a(n-1)-2+n)` -/
def P12697466543698061106.Spec : Prop :=
  ∀ n, P12697466543698061106.a n = A130102 n

end A130102

/-! ## A130102.P16140320662131099820

`2*(a(n-1)-(2-n))` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A130102.P16140320662131099820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2] fun n a =>
  2 * (a (n - 1) - (2 - (n : ℤ)))

end

end A130102.P16140320662131099820

namespace A130102

/-- `2*(a(n-1)-(2-n))` -/
def P16140320662131099820.Spec : Prop :=
  ∀ n, P16140320662131099820.a n = A130102 n

end A130102

/-! ## A130102.P2172808514036676287

`abs(2^n-(2*n+n-1))+n-1`
-/

namespace A130102.P2172808514036676287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - ((2 * n : ℤ) + ((n : ℤ) - 1))| + ((n : ℤ) - 1)

end

end A130102.P2172808514036676287

namespace A130102

/-- `abs(2^n-(2*n+n-1))+n-1` -/
def P2172808514036676287.Spec : Prop :=
  ∀ n, P2172808514036676287.a n = A130102 n

end A130102

/-! ## A130102.P17207157878626841279

`A005803(char[2]+n)`
-/

namespace A130102.P17207157878626841279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A130102.P17207157878626841279

namespace A130102

/-- `A005803(char[2]+n)` -/
def P17207157878626841279.Spec : Prop :=
  ∀ n, P17207157878626841279.a n = A130102 n

end A130102

/-! ## A130102.P8418763380618925310

`abs(2*n/(char[2]+1)-Δ[A000225(n)])`
-/

namespace A130102.P8418763380618925310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℚ) / (((if ∃ j, f1 j = n then 1 else 0) + 1 : ℕ) : ℚ) - (f2 (n + 1) - f2 n : ℚ)|

end

end A130102.P8418763380618925310

namespace A130102

/-- `abs(2*n/(char[2]+1)-Δ[A000225(n)])` -/
def P8418763380618925310.Spec : Prop :=
  ∀ n, P8418763380618925310.a n = (A130102 n : ℚ)

end A130102

/-! ## A130102.P8026571075909677137

`xor(A061761(n), A286521(n))`
-/

namespace A130102.P8026571075909677137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A061761 n) (A286521 n)

end

end A130102.P8026571075909677137

namespace A130102

/-- `xor(A061761(n), A286521(n))` -/
def P8026571075909677137.Spec : Prop :=
  ∀ n, P8026571075909677137.a n = A130102 n

end A130102

/-! ## A130102.P14214182567475250096

`round(sqrt(xor(n, (2*n-A155559(n))²+1)))`
-/

namespace A130102.P14214182567475250096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Int.xor (n : ℤ) (((2 * n : ℤ) - A155559 n) ^ 2 + 1) : ℝ))

end

end A130102.P14214182567475250096

namespace A130102

/-- `round(sqrt(xor(n, (2*n-A155559(n))²+1)))` -/
def P14214182567475250096.Spec : Prop :=
  ∀ n, P14214182567475250096.a n = A130102 n

end A130102

/-!
# A130103: Expansion of e.g.f. e^(2x)-(1+x)*e^x+x.

The programs for A130103, the canonical program `A130103.P14855528586207028289` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130103 has offset 0).

The definition of A130103 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130103.P6284177886983470683

`ogf((x-3x^2+5x^3-2x^4)/(1-4x+5x^2-2x^3))`
-/

namespace A130103.P6284177886983470683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 5, -2] [1, -4, 5, -2] n

end

end A130103.P6284177886983470683

namespace A130103

/-- `ogf((x-3x^2+5x^3-2x^4)/(1-4x+5x^2-2x^3))` -/
def P6284177886983470683.Spec : Prop :=
  ∀ n, P6284177886983470683.a n = A130103 n

end A130103

/-! ## A130103.P14855528586207028289

`A130102(n+1)/2`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A130103

/-- `A130102(n+1)/2` -/
def P14855528586207028289.Spec : Prop :=
  ∀ n, P14855528586207028289.a n = (A130103 n : ℚ)

end A130103

/-! ## A130103.P6827736309461556547

`char[1]+2^n-(n+1)`
-/

namespace A130103.P6827736309461556547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ((2 ^ n : ℤ) - (n + 1 : ℤ))

end

end A130103.P6827736309461556547

namespace A130103

/-- `char[1]+2^n-(n+1)` -/
def P6827736309461556547.Spec : Prop :=
  ∀ n, P6827736309461556547.a n = A130103 n

end A130103

/-! ## A130103.P17803420067252667546

`xor(xor(n, 2^n-1), char[1])`
-/

namespace A130103.P17803420067252667546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.xor (n : ℤ) ((2 ^ n : ℤ) - 1)) ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A130103.P17803420067252667546

namespace A130103

/-- `xor(xor(n, 2^n-1), char[1])` -/
def P17803420067252667546.Spec : Prop :=
  ∀ n, P17803420067252667546.a n = A130103 n

end A130103

/-! ## A130103.P12729510514093846952

`∑[or(3, 2*a(n-1))]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A130103.P12729510514093846952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  Nat.lor 3 (2 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130103.P12729510514093846952

namespace A130103

/-- `∑[or(3, 2*a(n-1))]` -/
def P12729510514093846952.Spec : Prop :=
  ∀ n, (P12729510514093846952.a n : ℤ) = A130103 n

end A130103

/-! ## A130103.P6667773281379716763

`∑[or(3, lcm(2, a(n-1)))]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A130103.P6667773281379716763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  Nat.lor 3 (Nat.lcm 2 (f1 (n - 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130103.P6667773281379716763

namespace A130103

/-- `∑[or(3, lcm(2, a(n-1)))]` -/
def P6667773281379716763.Spec : Prop :=
  ∀ n, (P6667773281379716763.a n : ℤ) = A130103 n

end A130103

/-! ## A130103.P4585360955223235856

`∑[2*a(n-1)+1]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A130103.P4585360955223235856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 3] fun n f1 =>
  2 * f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130103.P4585360955223235856

namespace A130103

/-- `∑[2*a(n-1)+1]` -/
def P4585360955223235856.Spec : Prop :=
  ∀ n, (P4585360955223235856.a n : ℤ) = A130103 n

end A130103

/-! ## A130103.P536712485057835373

`2*a(n-1)+n-1` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A130103.P536712485057835373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  2 * a (n - 1) + ((n : ℤ) - 1)

end

end A130103.P536712485057835373

namespace A130103

/-- `2*a(n-1)+n-1` -/
def P536712485057835373.Spec : Prop :=
  ∀ n, P536712485057835373.a n = A130103 n

end A130103

/-! ## A130103.P7003534455189942466

`∑[2*a(n-1)]-n` with `a(0)=0, a(1)=2, a(2)=1, a(3)=4`
-/

namespace A130103.P7003534455189942466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1, 4] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A130103.P7003534455189942466

namespace A130103

/-- `∑[2*a(n-1)]-n` -/
def P7003534455189942466.Spec : Prop :=
  ∀ n, P7003534455189942466.a n = A130103 n

end A130103

/-! ## A130103.P17177412669203196062

`2*(a(n-1)-(1-n)/2)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A130103.P17177412669203196062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  2 * (a (n - 1) - (1 - (n : ℤ) : ℚ) / 2)

end

end A130103.P17177412669203196062

namespace A130103

/-- `2*(a(n-1)-(1-n)/2)` -/
def P17177412669203196062.Spec : Prop :=
  ∀ n, P17177412669203196062.a n = (A130103 n : ℚ)

end A130103

/-! ## A130103.P8301628844978510025

`∑[a(n-1)+a(n-1)+1]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A130103.P8301628844978510025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130103.P8301628844978510025

namespace A130103

/-- `∑[a(n-1)+a(n-1)+1]` -/
def P8301628844978510025.Spec : Prop :=
  ∀ n, (P8301628844978510025.a n : ℤ) = A130103 n

end A130103

/-! ## A130103.P1356588792204862084

`floor(a(n-1)-1+a(n-1)+n)` with `a(0)=0, a(1)=1, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A130103.P1356588792204862084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 1) - 1 + (a (n - 1) + (n : ℤ))

end

end A130103.P1356588792204862084

namespace A130103

/-- `floor(a(n-1)-1+a(n-1)+n)` -/
def P1356588792204862084.Spec : Prop :=
  ∀ n, P1356588792204862084.a n = A130103 n

end A130103

/-! ## A130103.P6625293578350617527

`floor(n-(1-a(n-1)-a(n-1)))` with `a(0)=0, a(1)=1, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A130103.P6625293578350617527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  (n : ℤ) - (1 - a (n - 1) - a (n - 1))

end

end A130103.P6625293578350617527

namespace A130103

/-- `floor(n-(1-a(n-1)-a(n-1)))` -/
def P6625293578350617527.Spec : Prop :=
  ∀ n, P6625293578350617527.a n = A130103 n

end A130103

/-! ## A130103.P3558005837999211467

`a(n-1)+(a(n-1)-1)%a(n-1)+n` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A130103.P3558005837999211467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 1) + Int.tmod (a (n - 1) - 1) (a (n - 1)) + (n : ℤ)

end

end A130103.P3558005837999211467

namespace A130103

/-- `a(n-1)+(a(n-1)-1)%a(n-1)+n` -/
def P3558005837999211467.Spec : Prop :=
  ∀ n, P3558005837999211467.a n = A130103 n

end A130103

/-! ## A130103.P11704824044007795156

`A000295(char[1]+n)`
-/

namespace A130103.P11704824044007795156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A130103.P11704824044007795156

namespace A130103

/-- `A000295(char[1]+n)` -/
def P11704824044007795156.Spec : Prop :=
  ∀ n, P11704824044007795156.a n = A130103 n

end A130103

/-! ## A130103.P5351326680337110729

`or(char[1], A000295(n))`
-/

namespace A130103.P5351326680337110729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A000295 n)

end

end A130103.P5351326680337110729

namespace A130103

/-- `or(char[1], A000295(n))` -/
def P5351326680337110729.Spec : Prop :=
  ∀ n, P5351326680337110729.a n = A130103 n

end A130103

/-! ## A130103.P2810197388938402241

`xor(∑[1-A122958(n)], char[1])`
-/

namespace A130103.P2810197388938402241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A122958 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A130103.P2810197388938402241

namespace A130103

/-- `xor(∑[1-A122958(n)], char[1])` -/
def P2810197388938402241.Spec : Prop :=
  ∀ n, P2810197388938402241.a n = A130103 n

end A130103

/-! ## A130103.P8439264790801801664

`xor(abs(2-A000051(n)+n), char[1])`
-/

namespace A130103.P8439264790801801664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor |2 - A000051 n + (n : ℤ)| ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A130103.P8439264790801801664

namespace A130103

/-- `xor(abs(2-A000051(n)+n), char[1])` -/
def P8439264790801801664.Spec : Prop :=
  ∀ n, P8439264790801801664.a n = A130103 n

end A130103

/-! ## A130103.P9533802294723054781

`xor(A000295(n), A063524(n))`
-/

namespace A130103.P9533802294723054781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000295 n) (A063524 n)

end

end A130103.P9533802294723054781

namespace A130103

/-- `xor(A000295(n), A063524(n))` -/
def P9533802294723054781.Spec : Prop :=
  ∀ n, P9533802294723054781.a n = A130103 n

end A130103

/-! ## A130103.P10470800165174781602

`max(A000035(n), A000295(n))`
-/

namespace A130103.P10470800165174781602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A000035 n) (A000295 n)

end

end A130103.P10470800165174781602

namespace A130103

/-- `max(A000035(n), A000295(n))` -/
def P10470800165174781602.Spec : Prop :=
  ∀ n, P10470800165174781602.a n = A130103 n

end A130103

/-!
# A130104: Expansion of x(1-3x+5x^2-2x^3)/((1-x)^3*(1-2x)).

The programs for A130104, the canonical program `A130104.P8211149211931435039` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130104 has offset 0).

The definition of A130104 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-3x^2+5x^3-2x^4)/(1-5x+9x^2-7x^3+2x^4))` (program `A130104.P8211149211931435039`, by `A130104.P8211149211931435039.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130104.P8211149211931435039

`ogf((x-3x^2+5x^3-2x^4)/(1-5x+9x^2-7x^3+2x^4))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130104

/-- `ogf((x-3x^2+5x^3-2x^4)/(1-5x+9x^2-7x^3+2x^4))` -/
def P8211149211931435039.Spec : Prop :=
  ∀ n, P8211149211931435039.a n = A130104 n

theorem P8211149211931435039.correct : P8211149211931435039.Spec := by
  intro n
  simp only [A130104]

end A130104

/-! ## A130104.P10248219629835831682

`∑[char[1]+2^n-(n+1)]`
-/

namespace A130104.P10248219629835831682
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + ((2 ^ n : ℤ) - (n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130104.P10248219629835831682

namespace A130104

/-- `∑[char[1]+2^n-(n+1)]` -/
def P10248219629835831682.Spec : Prop :=
  ∀ n, P10248219629835831682.a n = A130104 n

end A130104

/-! ## A130104.P16245387754957193764

`2*a(n-1)+∑[n-1]` with `a(0)=0, a(1)=1`
-/

namespace A130104.P16245387754957193764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * a (n - 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130104.P16245387754957193764

namespace A130104

/-- `2*a(n-1)+∑[n-1]` -/
def P16245387754957193764.Spec : Prop :=
  ∀ n, P16245387754957193764.a n = A130104 n

/-- Found by the tactic `generating_function`. -/
theorem P16245387754957193764.correct : P16245387754957193764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130104, Nat.add_sub_cancel, A130104.P16245387754957193764.f1, A130104.P16245387754957193764.a, A130104.P8211149211931435039.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A130104

/-! ## A130104.P1690538204840440788

`record[or(2, 2^n)]-(n+3)-∑[n]`
-/

namespace A130104.P1690538204840440788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (2 ^ n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n + 3 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A130104.P1690538204840440788

namespace A130104

/-- `record[or(2, 2^n)]-(n+3)-∑[n]` -/
def P1690538204840440788.Spec : Prop :=
  ∀ n, P1690538204840440788.a n = A130104 n

end A130104

/-! ## A130104.P13299130985701711797

`2^n+a(n-1)-(n+1)` with `a(0)=0, a(1)=1`
-/

namespace A130104.P13299130985701711797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 ^ n : ℤ) + (a (n - 1) - (n + 1 : ℤ))

end

end A130104.P13299130985701711797

namespace A130104

/-- `2^n+a(n-1)-(n+1)` -/
def P13299130985701711797.Spec : Prop :=
  ∀ n, P13299130985701711797.a n = A130104 n

/-- Found by the tactic `generating_function`. -/
theorem P13299130985701711797.correct : P13299130985701711797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130104, Nat.add_sub_cancel, A130104.P13299130985701711797.a, A130104.P8211149211931435039.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A130104

/-! ## A130104.P3318141811671475871

`∑[lcm(2, a(n-1))+1]-∑[n]` with `a(0)=0, a(1)=2`
-/

namespace A130104.P3318141811671475871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Nat.lcm 2 (f1 (n - 1)) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A130104.P3318141811671475871

namespace A130104

/-- `∑[lcm(2, a(n-1))+1]-∑[n]` -/
def P3318141811671475871.Spec : Prop :=
  ∀ n, P3318141811671475871.a n = A130104 n

end A130104

/-! ## A130104.P2054136747478449536

`ceil(atan(n+1))^(n+1)-∑[n+1]`
-/

namespace A130104.P2054136747478449536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ)⌉ ^ (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A130104.P2054136747478449536

namespace A130104

/-- `ceil(atan(n+1))^(n+1)-∑[n+1]` -/
def P2054136747478449536.Spec : Prop :=
  ∀ n, P2054136747478449536.a n = A130104 n

end A130104

/-! ## A130104.P16347240377703316022

`2^((n+1)%(n+1)²)-∑[n+1]`
-/

namespace A130104.P16347240377703316022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ ((n + 1) % (n + 1) ^ 2) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A130104.P16347240377703316022

namespace A130104

/-- `2^((n+1)%(n+1)²)-∑[n+1]` -/
def P16347240377703316022.Spec : Prop :=
  ∀ n, P16347240377703316022.a n = A130104 n

end A130104

/-! ## A130104.P2561161628947215357

`a(n-1)+∑[n-1]+a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A130104.P2561161628947215357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A130104.P2561161628947215357

namespace A130104

/-- `a(n-1)+∑[n-1]+a(n-1)` -/
def P2561161628947215357.Spec : Prop :=
  ∀ n, P2561161628947215357.a n = A130104 n

/-- Found by the tactic `generating_function`. -/
theorem P2561161628947215357.correct : P2561161628947215357.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130104, Nat.add_sub_cancel, A130104.P2561161628947215357.f1, A130104.P2561161628947215357.a, A130104.P8211149211931435039.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A130104

/-! ## A130104.P12082273341359338635

`2*∑[A130103(n)/2]`
-/

namespace A130104.P12082273341359338635
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130103 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130104.P12082273341359338635

namespace A130104

/-- `2*∑[A130103(n)/2]` -/
def P12082273341359338635.Spec : Prop :=
  ∀ n, P12082273341359338635.a n = (A130104 n : ℚ)

end A130104

/-! ## A130104.P14837851293518753350

`A076878(n+1)-∑[n]`
-/

namespace A130104.P14837851293518753350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076878 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A130104.P14837851293518753350

namespace A130104

/-- `A076878(n+1)-∑[n]` -/
def P14837851293518753350.Spec : Prop :=
  ∀ n, P14837851293518753350.a n = A130104 n

end A130104

/-! ## A130104.P16441208376798664623

`∑[A296965(n)-n]+n`
-/

namespace A130104.P16441208376798664623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296965 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A130104.P16441208376798664623

namespace A130104

/-- `∑[A296965(n)-n]+n` -/
def P16441208376798664623.Spec : Prop :=
  ∀ n, P16441208376798664623.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16441208376798664623.correct : P16441208376798664623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P16441208376798664623.f1, A130104.P16441208376798664623.a, A130104.P8211149211931435039.a] [A296965, A296965.P14080696877631728677.a]

end A130104

/-! ## A130104.P1408991038215872674

`A080522(n+1)-(n+1)`
-/

namespace A130104.P1408991038215872674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080522 (n + 1) - (n + 1 : ℤ)

end

end A130104.P1408991038215872674

namespace A130104

/-- `A080522(n+1)-(n+1)` -/
def P1408991038215872674.Spec : Prop :=
  ∀ n, P1408991038215872674.a n = A130104 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1408991038215872674.correct : P1408991038215872674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130104, Nat.add_sub_cancel, A130104.P1408991038215872674.a, A130104.P8211149211931435039.a, A080522, A080522.P8175323926790393655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -3, 5, -2] [1, -5, 9, -7, 2] [1] [1, -5, 9, -7, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A130104

/-! ## A130104.P3207588793412892424

`A132732(n)-(C(n, 2)+1)`
-/

namespace A130104.P3207588793412892424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132732 n - (Nat.choose n 2 + 1 : ℤ)

end

end A130104.P3207588793412892424

namespace A130104

/-- `A132732(n)-(C(n, 2)+1)` -/
def P3207588793412892424.Spec : Prop :=
  ∀ n, P3207588793412892424.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3207588793412892424.correct : P3207588793412892424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P3207588793412892424.a, A130104.P8211149211931435039.a] [A132732, A132732.P5453374968698953110.a]

end A130104

/-! ## A130104.P7837606028541512776

`A000295(n)+a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A130104.P7837606028541512776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000295 n + a (n - 1)

end

end A130104.P7837606028541512776

namespace A130104

/-- `A000295(n)+a(n-1)` -/
def P7837606028541512776.Spec : Prop :=
  ∀ n, P7837606028541512776.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7837606028541512776.correct : P7837606028541512776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P7837606028541512776.a, A130104.P8211149211931435039.a] [A000295, A000295.P9955939544913215267.a]

end A130104

/-! ## A130104.P17838063049555736910

`A151821(n+1)-∑[n+1]`
-/

namespace A130104.P17838063049555736910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A130104.P17838063049555736910

namespace A130104

/-- `A151821(n+1)-∑[n+1]` -/
def P17838063049555736910.Spec : Prop :=
  ∀ n, P17838063049555736910.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17838063049555736910.correct : P17838063049555736910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P17838063049555736910.f1, A130104.P17838063049555736910.a, A130104.P8211149211931435039.a] [A151821, A151821.P6425832466505603123.a]

end A130104

/-! ## A130104.P10885006579780333204

`A029746(2*n)-∑[n+1]`
-/

namespace A130104.P10885006579780333204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 (2 * n) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A130104.P10885006579780333204

namespace A130104

/-- `A029746(2*n)-∑[n+1]` -/
def P10885006579780333204.Spec : Prop :=
  ∀ n, P10885006579780333204.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10885006579780333204.correct : P10885006579780333204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P10885006579780333204.f1, A130104.P10885006579780333204.a, A130104.P8211149211931435039.a] [A029746, A029746.P15943029397173327638.a]

end A130104

/-! ## A130104.P4939229203695557762

`A063759(2*n)-∑[n+1]`
-/

namespace A130104.P4939229203695557762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 (2 * n) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A130104.P4939229203695557762

namespace A130104

/-- `A063759(2*n)-∑[n+1]` -/
def P4939229203695557762.Spec : Prop :=
  ∀ n, P4939229203695557762.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4939229203695557762.correct : P4939229203695557762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P4939229203695557762.f1, A130104.P4939229203695557762.a, A130104.P8211149211931435039.a] [A063759, A063759.P13169766541335737416.a]

end A130104

/-! ## A130104.P657878258245303879

`∑[2^n-n]-A028310(n)`
-/

namespace A130104.P657878258245303879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A028310 n

end

end A130104.P657878258245303879

namespace A130104

/-- `∑[2^n-n]-A028310(n)` -/
def P657878258245303879.Spec : Prop :=
  ∀ n, P657878258245303879.a n = A130104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P657878258245303879.correct : P657878258245303879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130104] [A130104.P657878258245303879.f1, A130104.P657878258245303879.a, A130104.P8211149211931435039.a] [A028310, A028310.P18130301328277559831.a]

end A130104

/-! ## A130104.P6776178094484955796

`A083706(n)-A027379(n)`
-/

namespace A130104.P6776178094484955796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083706 n - A027379 n

end

end A130104.P6776178094484955796

namespace A130104

/-- `A083706(n)-A027379(n)` -/
def P6776178094484955796.Spec : Prop :=
  ∀ n, P6776178094484955796.a n = A130104 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6776178094484955796.correct : P6776178094484955796.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130104, Nat.add_sub_cancel, A130104.P6776178094484955796.a, A130104.P8211149211931435039.a, A027379, A027379.P3821395861380606803.a, A083706, A083706.P3138796942253283829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -3, 5, -2] [1, -5, 9, -7, 2] [1] [1, -5, 9, -7, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1, -1] [1, -3, 3, -1] [1, -2] [1, -5, 9, -7, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A130104

/-!
# A130105: a(n) = (2n)! * B_n, where B_n = n-th Bernoulli number.

The programs for A130105, there is no canonical definition to state claims against.
-/

/-! ## A130105.P13180631189919652599

`A134833(n)*A152768(A148774(n))`
-/

namespace A130105.P13180631189919652599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134833 n * A152768 (A148774 n).toNat

end

end A130105.P13180631189919652599

/-!
# A130106: A051731 * diagonalized matrix of A063659.

The programs for A130106, the canonical program `A130106.P5653707462542104831` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130106 has offset 1).

The definition of A130106 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130106.P16806762386496506169

`∑{d}[A127093(1+n), A130107(#)]`
-/

namespace A130106.P16806762386496506169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127093 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A130107 d

end

end A130106.P16806762386496506169

namespace A130106

/-- `∑{d}[A127093(1+n), A130107(#)]` -/
def P16806762386496506169.Spec : Prop :=
  ∀ n, P16806762386496506169.a n = A130106 (n + 1)

end A130106

/-! ## A130106.P5653707462542104831

`A051731(n+1)*A063659(A002260(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A130106

/-- `A051731(n+1)*A063659(A002260(n+1))` -/
def P5653707462542104831.Spec : Prop :=
  ∀ n, P5653707462542104831.a n = A130106 (n + 1)

theorem P5653707462542104831.correct : P5653707462542104831.Spec := by
  intro n
  simp only [A130106, Nat.add_sub_cancel]

end A130106

/-! ## A130106.P12496614903449493444

`A051731(n+1)*A063659(A002262(n)+1)`
-/

namespace A130106.P12496614903449493444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A063659 (A002262 n + 1).toNat

end

end A130106.P12496614903449493444

namespace A130106

/-- `A051731(n+1)*A063659(A002262(n)+1)` -/
def P12496614903449493444.Spec : Prop :=
  ∀ n, P12496614903449493444.a n = A130106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12496614903449493444.correct : P12496614903449493444.Spec := by
  intro n
  simp only [A130106, Nat.add_sub_cancel, A130106.P12496614903449493444.a, A130106.P5653707462542104831.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A051731, A051731.P11318043630102858095.a, A063659, A063659.P17976112420004081821.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A063658, A063658.P2835377320300210005.f1, A063658.P2835377320300210005.a, A000010, A000010.P4673923239450215316.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130106

/-! ## A130106.P15248630742497547626

`A051731(n+1)*A063659(A050873(n+1))`
-/

namespace A130106.P15248630742497547626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A063659 (A050873 (n + 1)).toNat

end

end A130106.P15248630742497547626

namespace A130106

/-- `A051731(n+1)*A063659(A050873(n+1))` -/
def P15248630742497547626.Spec : Prop :=
  ∀ n, P15248630742497547626.a n = A130106 (n + 1)

end A130106

/-! ## A130106.P2231730208392112357

`A051731(n+1)*A063659(A123275(n+1))`
-/

namespace A130106.P2231730208392112357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A063659 (A123275 (n + 1)).toNat

end

end A130106.P2231730208392112357

namespace A130106

/-- `A051731(n+1)*A063659(A123275(n+1))` -/
def P2231730208392112357.Spec : Prop :=
  ∀ n, P2231730208392112357.a n = A130106 (n + 1)

end A130106

/-! ## A130106.P8426210392545099234

`A051731(n+1)*A063659(A307662(n+1))`
-/

namespace A130106.P8426210392545099234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A063659 (A307662 (n + 1)).toNat

end

end A130106.P8426210392545099234

namespace A130106

/-- `A051731(n+1)*A063659(A307662(n+1))` -/
def P8426210392545099234.Spec : Prop :=
  ∀ n, P8426210392545099234.a n = A130106 (n + 1)

end A130106

/-! ## A130106.P15670879614776155120

`A051731(n+1)*A063659(A112544(n+1))`
-/

namespace A130106.P15670879614776155120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A063659 (A112544 (n + 1)).toNat

end

end A130106.P15670879614776155120

namespace A130106

/-- `A051731(n+1)*A063659(A112544(n+1))` -/
def P15670879614776155120.Spec : Prop :=
  ∀ n, P15670879614776155120.a n = A130106 (n + 1)

end A130106

/-!
# A130107: Möbius transform of A063659.

The programs for A130107, the canonical program `A130107.P11745405778003538938` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130107 has offset 1).

The definition of A130107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130107.P11745405778003538938

`∑{d}[n+1, A008683((n+1)/#)*A063659(#)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A130107

/-- `∑{d}[n+1, A008683((n+1)/#)*A063659(#)]` -/
def P11745405778003538938.Spec : Prop :=
  ∀ n, P11745405778003538938.a n = A130107 (n + 1)

theorem P11745405778003538938.correct : P11745405778003538938.Spec := by
  intro n
  simp only [A130107, Nat.add_sub_cancel]

end A130107

/-! ## A130107.P13814175775054144449

`∑{d}[n+1, #*A307445((n+1)/#)]`
-/

namespace A130107.P13814175775054144449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A307445 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P13814175775054144449

namespace A130107

/-- `∑{d}[n+1, #*A307445((n+1)/#)]` -/
def P13814175775054144449.Spec : Prop :=
  ∀ n, P13814175775054144449.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P1632316519779515587

`∑{d}[n+1, A001615(#)*A007427((n+1)/#)]`
-/

namespace A130107.P1632316519779515587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001615 d * A007427 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P1632316519779515587

namespace A130107

/-- `∑{d}[n+1, A001615(#)*A007427((n+1)/#)]` -/
def P1632316519779515587.Spec : Prop :=
  ∀ n, P1632316519779515587.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P16223997083271008653

`∑{d}[n+1, A007431(#)*A008966((n+1)/#)]`
-/

namespace A130107.P16223997083271008653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A008966 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P16223997083271008653

namespace A130107

/-- `∑{d}[n+1, A007431(#)*A008966((n+1)/#)]` -/
def P16223997083271008653.Spec : Prop :=
  ∀ n, P16223997083271008653.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P9572911427615682127

`∑{d}[n+1, A007432(#)*A034444((n+1)/#)]`
-/

namespace A130107.P9572911427615682127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007432 d * A034444 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P9572911427615682127

namespace A130107

/-- `∑{d}[n+1, A007432(#)*A034444((n+1)/#)]` -/
def P9572911427615682127.Spec : Prop :=
  ∀ n, P9572911427615682127.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P1988406999421660602

`∑{d}[n+1, A007428(#)*A060648((n+1)/#)]`
-/

namespace A130107.P1988406999421660602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A060648 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P1988406999421660602

namespace A130107

/-- `∑{d}[n+1, A007428(#)*A060648((n+1)/#)]` -/
def P1988406999421660602.Spec : Prop :=
  ∀ n, P1988406999421660602.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P4965709023616471461

`∑{d}[n+1, A000010(#)*A271102((n+1)/#)]`
-/

namespace A130107.P4965709023616471461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A271102 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P4965709023616471461

namespace A130107

/-- `∑{d}[n+1, A000010(#)*A271102((n+1)/#)]` -/
def P4965709023616471461.Spec : Prop :=
  ∀ n, P4965709023616471461.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P10059929958805484404

`∑{d}[n+1, A060724(#)*A247343((n+1)/#)]`
-/

namespace A130107.P10059929958805484404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A060724 d * A247343 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P10059929958805484404

namespace A130107

/-- `∑{d}[n+1, A060724(#)*A247343((n+1)/#)]` -/
def P10059929958805484404.Spec : Prop :=
  ∀ n, P10059929958805484404.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P13099622807102242575

`∑{d}[n+1, A029935(#)*A328729((n+1)/#)]`
-/

namespace A130107.P13099622807102242575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A029935 d * A328729 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P13099622807102242575

namespace A130107

/-- `∑{d}[n+1, A029935(#)*A328729((n+1)/#)]` -/
def P13099622807102242575.Spec : Prop :=
  ∀ n, P13099622807102242575.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P15380059113883922844

`∑{d}[n+1, A046692(#)*A322577((n+1)/#)]`
-/

namespace A130107.P15380059113883922844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A322577 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P15380059113883922844

namespace A130107

/-- `∑{d}[n+1, A046692(#)*A322577((n+1)/#)]` -/
def P15380059113883922844.Spec : Prop :=
  ∀ n, P15380059113883922844.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P5799847369527234325

`∑{d}[n+1, A038040(#)*A347090((n+1)/#)]`
-/

namespace A130107.P5799847369527234325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038040 d * A347090 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P5799847369527234325

namespace A130107

/-- `∑{d}[n+1, A038040(#)*A347090((n+1)/#)]` -/
def P5799847369527234325.Spec : Prop :=
  ∀ n, P5799847369527234325.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P8859702083185687475

`∑{d}[n+1, A062369(#)*A341831((n+1)/#)]`
-/

namespace A130107.P8859702083185687475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062369 d * A341831 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P8859702083185687475

namespace A130107

/-- `∑{d}[n+1, A062369(#)*A341831((n+1)/#)]` -/
def P8859702083185687475.Spec : Prop :=
  ∀ n, P8859702083185687475.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P5021321522374595549

`∑{d}[n+1, A126246(#)*A359548((n+1)/#)]`
-/

namespace A130107.P5021321522374595549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A126246 d * A359548 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P5021321522374595549

namespace A130107

/-- `∑{d}[n+1, A126246(#)*A359548((n+1)/#)]` -/
def P5021321522374595549.Spec : Prop :=
  ∀ n, P5021321522374595549.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P5845377376210301493

`∑{d}[n+1, A254926(#)*A307427((n+1)/#)]`
-/

namespace A130107.P5845377376210301493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A254926 d * A307427 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P5845377376210301493

namespace A130107

/-- `∑{d}[n+1, A254926(#)*A307427((n+1)/#)]` -/
def P5845377376210301493.Spec : Prop :=
  ∀ n, P5845377376210301493.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P14941688221346731671

`∑{d}[n+1, A291784(#)*A369453((n+1)/#)]`
-/

namespace A130107.P14941688221346731671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A291784 d * A369453 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P14941688221346731671

namespace A130107

/-- `∑{d}[n+1, A291784(#)*A369453((n+1)/#)]` -/
def P14941688221346731671.Spec : Prop :=
  ∀ n, P14941688221346731671.a n = A130107 (n + 1)

end A130107

/-! ## A130107.P84793249040483339

`∑{d}[n+1, A355837(#)*A385134((n+1)/#)]`
-/

namespace A130107.P84793249040483339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A355837 d * A385134 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A130107.P84793249040483339

namespace A130107

/-- `∑{d}[n+1, A355837(#)*A385134((n+1)/#)]` -/
def P84793249040483339.Spec : Prop :=
  ∀ n, P84793249040483339.a n = A130107 (n + 1)

end A130107

/-!
# A130112: Primes prime(n) such that 10*prime(n)+prime(n+2) is not prime.

The programs for A130112, there is no canonical definition to state claims against.
-/

/-! ## A130112.P7158980673132686576

`p?[A132042(A028310(n))*A248195(n)]`
-/

namespace A130112.P7158980673132686576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132042 (A028310 n).toNat * A248195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130112.P7158980673132686576

/-! ## A130112.P16697019284961948121

`p?[A213711(A000124(n))+A133137(n+1)]`
-/

namespace A130112.P16697019284961948121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213711 (A000124 n).toNat + A133137 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130112.P16697019284961948121

/-! ## A130112.P6039381862428102674

`A333242(n+4)%A333244(A333261(n+1))`
-/

namespace A130112.P6039381862428102674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333242 (n + 4)) (A333244 (A333261 (n + 1)).toNat)

end

end A130112.P6039381862428102674

/-! ## A130112.P13889639583772341940

`A020632(n+5)%A000040(A020627(2*n+1))`
-/

namespace A130112.P13889639583772341940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020632 (n + 5)) (A000040 (A020627 (2 * n + 1)).toNat)

end

end A130112.P13889639583772341940

/-! ## A130112.P2552446925295495845

`filter[A133137(2*(n+1)), A373338(#)]`
-/

namespace A130112.P2552446925295495845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133137 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A130112.P2552446925295495845

/-!
# A130113: Moebius transform of A037019.

The programs for A130113, there is no canonical definition to state claims against.
-/

/-! ## A130113.P151090902150151480

`A130115(∑[1+n])`
-/

namespace A130113.P151090902150151480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130115 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130113.P151090902150151480

/-!
# A130114: Inverse Moebius transform of A037019.

The programs for A130114, the canonical program `A130114.P4441714090682838899` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130114 has offset 1).

The definition of A130114 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130114.P4441714090682838899

`∑{d}[1+n, A037019(#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A130114

/-- `∑{d}[1+n, A037019(#)]` -/
def P4441714090682838899.Spec : Prop :=
  ∀ n, P4441714090682838899.a n = A130114 (n + 1)

theorem P4441714090682838899.correct : P4441714090682838899.Spec := by
  intro n
  simp only [A130114, Nat.add_sub_cancel]

end A130114

/-! ## A130114.P14836791399916804519

`∑{d}[A290641(1+n), A181821(#)]`
-/

namespace A130114.P14836791399916804519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290641 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A181821 d

end

end A130114.P14836791399916804519

namespace A130114

/-- `∑{d}[A290641(1+n), A181821(#)]` -/
def P14836791399916804519.Spec : Prop :=
  ∀ n, P14836791399916804519.a n = A130114 (n + 1)

end A130114

/-! ## A130114.P7155000611693915180

`∑{d}[A187829(n+1), A131886(A096276(#))]`
-/

namespace A130114.P7155000611693915180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A131886 (A096276 d).toNat

end

end A130114.P7155000611693915180

namespace A130114

/-- `∑{d}[A187829(n+1), A131886(A096276(#))]` -/
def P7155000611693915180.Spec : Prop :=
  ∀ n, P7155000611693915180.a n = A130114 (n + 1)

end A130114

/-! ## A130114.P16230284861070512258

`∑{d}[n+1, A093819(A276044(#))]`
-/

namespace A130114.P16230284861070512258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A093819 (A276044 d).toNat

end

end A130114.P16230284861070512258

namespace A130114

/-- `∑{d}[n+1, A093819(A276044(#))]` -/
def P16230284861070512258.Spec : Prop :=
  ∀ n, P16230284861070512258.a n = A130114 (n + 1)

end A130114

/-!
# A130115: Inverse Moebius transform of A130113 as a diagonalized matrix.

The programs for A130115, there is no canonical definition to state claims against.
-/

/-! ## A130115.P11197064808210459584

`A051731(n+1)*A130113(A002260(n+1))`
-/

namespace A130115.P11197064808210459584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A130113 (A002260 (n + 1)).toNat

end

end A130115.P11197064808210459584

/-! ## A130115.P15041090342478995304

`A051731(n+1)*A130113(A050873(n+1))`
-/

namespace A130115.P15041090342478995304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A130113 (A050873 (n + 1)).toNat

end

end A130115.P15041090342478995304

/-! ## A130115.P2338814470887021611

`C(2, A173541(n+1)²)*A130113(A002260(n+1))`
-/

namespace A130115.P2338814470887021611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (A173541 (n + 1) ^ 2).toNat : ℤ) * A130113 (A002260 (n + 1)).toNat

end

end A130115.P2338814470887021611

/-! ## A130115.P7563790071669067916

`C(2, A173541(n+1)²)*A130113(A050873(n+1))`
-/

namespace A130115.P7563790071669067916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (A173541 (n + 1) ^ 2).toNat : ℤ) * A130113 (A050873 (n + 1)).toNat

end

end A130115.P7563790071669067916

/-! ## A130115.P9306594472892468976

`floor(1/A107435(n+1))*A130113(A002260(n+1))`
-/

namespace A130115.P9306594472892468976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A107435 (n + 1) : ℚ)⌋ * A130113 (A002260 (n + 1)).toNat

end

end A130115.P9306594472892468976

/-! ## A130115.P7892892944017389268

`floor(1/A107435(n+1))*A130113(A050873(n+1))`
-/

namespace A130115.P7892892944017389268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A107435 (n + 1) : ℚ)⌋ * A130113 (A050873 (n + 1)).toNat

end

end A130115.P7892892944017389268

/-! ## A130115.P6220041840066462480

`C(2, A048158(n+1)+2)*A130113(A002260(n+1))`
-/

namespace A130115.P6220041840066462480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (A048158 (n + 1) + 2).toNat : ℤ) * A130113 (A002260 (n + 1)).toNat

end

end A130115.P6220041840066462480

/-! ## A130115.P301974704006726887

`C(2, A048158(n+1)+2)*A130113(A050873(n+1))`
-/

namespace A130115.P301974704006726887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (A048158 (n + 1) + 2).toNat : ℤ) * A130113 (A050873 (n + 1)).toNat

end

end A130115.P301974704006726887

/-! ## A130115.P15795730568297045950

`ceil(A286239(n+1)/(n+1))*A130113(A002260(n+1))`
-/

namespace A130115.P15795730568297045950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A286239 (n + 1) : ℚ) / (n + 1 : ℚ)⌉ * A130113 (A002260 (n + 1)).toNat

end

end A130115.P15795730568297045950

/-! ## A130115.P10068876951134518859

`A051731(n+1)*A130113(A134840(n+1))`
-/

namespace A130115.P10068876951134518859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A130113 (A134840 (n + 1)).toNat

end

end A130115.P10068876951134518859

/-!
# A130116: Inverse Moebius transform of a diagonalized matrix of A007436.

The programs for A130116, the canonical program `A130116.P11405849371930154849` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130116 has offset 1).

The definition of A130116 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130116.P7177381448326187967

`A007436(col(n)+1)*A051731(n+1)`
-/

namespace A130116.P7177381448326187967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007436 (SequenceMachineLib.triCol n + 1) * A051731 (n + 1)

end

end A130116.P7177381448326187967

namespace A130116

/-- `A007436(col(n)+1)*A051731(n+1)` -/
def P7177381448326187967.Spec : Prop :=
  ∀ n, P7177381448326187967.a n = A130116 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7177381448326187967.correct : P7177381448326187967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130116] [A130116.P7177381448326187967.a, A130116.P11405849371930154849.a] [A002260, A002260.P9170571874073898642.a, A007436, A007436.P2979354749986900040.f1, A007436.P2979354749986900040.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A000045, A000045.P11838749114346432762.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A048158, A048158.P1757030368331788429.a]

end A130116

/-! ## A130116.P11405849371930154849

`A007436(A002260(n+1))*A051731(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A130116

/-- `A007436(A002260(n+1))*A051731(n+1)` -/
def P11405849371930154849.Spec : Prop :=
  ∀ n, P11405849371930154849.a n = A130116 (n + 1)

theorem P11405849371930154849.correct : P11405849371930154849.Spec := by
  intro n
  simp only [A130116, Nat.add_sub_cancel]

end A130116

/-! ## A130116.P7764437204944875639

`A007436(A002262(n)+1)*A051731(n+1)`
-/

namespace A130116.P7764437204944875639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007436 (A002262 n + 1).toNat * A051731 (n + 1)

end

end A130116.P7764437204944875639

namespace A130116

/-- `A007436(A002262(n)+1)*A051731(n+1)` -/
def P7764437204944875639.Spec : Prop :=
  ∀ n, P7764437204944875639.a n = A130116 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7764437204944875639.correct : P7764437204944875639.Spec := by
  intro n
  simp only [A130116, Nat.add_sub_cancel, A130116.P7764437204944875639.a, A130116.P11405849371930154849.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A007436, A007436.P2979354749986900040.f1, A007436.P2979354749986900040.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A000045, A000045.P11838749114346432762.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130116

/-! ## A130116.P6670841592636903222

`A007436(A050873(n+1))*A051731(n+1)`
-/

namespace A130116.P6670841592636903222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007436 (A050873 (n + 1)).toNat * A051731 (n + 1)

end

end A130116.P6670841592636903222

namespace A130116

/-- `A007436(A050873(n+1))*A051731(n+1)` -/
def P6670841592636903222.Spec : Prop :=
  ∀ n, P6670841592636903222.a n = A130116 (n + 1)

end A130116

/-! ## A130116.P5580542649340112329

`A007436(A123275(n+1))*A051731(n+1)`
-/

namespace A130116.P5580542649340112329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007436 (A123275 (n + 1)).toNat * A051731 (n + 1)

end

end A130116.P5580542649340112329

namespace A130116

/-- `A007436(A123275(n+1))*A051731(n+1)` -/
def P5580542649340112329.Spec : Prop :=
  ∀ n, P5580542649340112329.a n = A130116 (n + 1)

end A130116

/-! ## A130116.P7614976242206510252

`A007436(val(A018900(n+1), 2)+1)*A051731(n+1)`
-/

namespace A130116.P7614976242206510252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007436 (SequenceMachineLib.valuation (A018900 (n + 1)).toNat 2 + 1) * A051731 (n + 1)

end

end A130116.P7614976242206510252

namespace A130116

/-- `A007436(val(A018900(n+1), 2)+1)*A051731(n+1)` -/
def P7614976242206510252.Spec : Prop :=
  ∀ n, P7614976242206510252.a n = A130116 (n + 1)

end A130116

/-! ## A130116.P17781766916243213888

`A000007(A048158(n+1))*A007436(A002260(n+1))`
-/

namespace A130116.P17781766916243213888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A048158 (n + 1)).toNat * A007436 (A002260 (n + 1)).toNat

end

end A130116.P17781766916243213888

namespace A130116

/-- `A000007(A048158(n+1))*A007436(A002260(n+1))` -/
def P17781766916243213888.Spec : Prop :=
  ∀ n, P17781766916243213888.a n = A130116 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17781766916243213888.correct : P17781766916243213888.Spec := by
  intro n
  simp only [A130116, Nat.add_sub_cancel, A130116.P17781766916243213888.a, A130116.P11405849371930154849.a, A000007, A000007.P6599383543502402472.a, A002260, A002260.P9170571874073898642.a, A007436, A007436.P2979354749986900040.f1, A007436.P2979354749986900040.a, A048158, A048158.P1757030368331788429.a, A051731, A051731.P11318043630102858095.a, A000045, A000045.P11838749114346432762.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130116

/-! ## A130116.P1242471125552073870

`A007436(A112544(n+1))*A051731(n+1)`
-/

namespace A130116.P1242471125552073870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007436 (A112544 (n + 1)).toNat * A051731 (n + 1)

end

end A130116.P1242471125552073870

namespace A130116

/-- `A007436(A112544(n+1))*A051731(n+1)` -/
def P1242471125552073870.Spec : Prop :=
  ∀ n, P1242471125552073870.a n = A130116 (n + 1)

end A130116

/-! ## A130116.P15022744029286099122

`A000120(A143425(n+1))*A007436(A002260(n+1))`
-/

namespace A130116.P15022744029286099122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A143425 (n + 1)).toNat * A007436 (A002260 (n + 1)).toNat

end

end A130116.P15022744029286099122

namespace A130116

/-- `A000120(A143425(n+1))*A007436(A002260(n+1))` -/
def P15022744029286099122.Spec : Prop :=
  ∀ n, P15022744029286099122.a n = A130116 (n + 1)

end A130116

/-! ## A130116.P4497380181674206022

`A000120(A143425(n+1))*A007436(A050873(n+1))`
-/

namespace A130116.P4497380181674206022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A143425 (n + 1)).toNat * A007436 (A050873 (n + 1)).toNat

end

end A130116.P4497380181674206022

namespace A130116

/-- `A000120(A143425(n+1))*A007436(A050873(n+1))` -/
def P4497380181674206022.Spec : Prop :=
  ∀ n, P4497380181674206022.a n = A130116 (n + 1)

end A130116

/-!
# A130117: Numerators of the central moments of the distribution of areas for triangles picked at random in a triangle of unit area.

The programs for A130117, there is no canonical definition to state claims against.
-/

/-! ## A130117.P2966316896737613273

`A134074(n+2)-∑[A068555(n)]`
-/

namespace A130117.P2966316896737613273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068555 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134074 (n + 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130117.P2966316896737613273

/-!
# A130119: a(n) = gcd(n^2 - 19, 45).

The programs for A130119, the canonical program `A130119.P13113067753941410840` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130119 has offset 1).

The definition of A130119 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd((n+1)²-19, 45)` (program `A130119.P13113067753941410840`, by `A130119.P13113067753941410840.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130119.P13113067753941410840

`gcd((n+1)²-19, 45)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130119

/-- `gcd((n+1)²-19, 45)` -/
def P13113067753941410840.Spec : Prop :=
  ∀ n, (P13113067753941410840.a n : ℤ) = A130119 (n + 1)

theorem P13113067753941410840.correct : P13113067753941410840.Spec := by
  intro n
  simp only [A130119, Nat.add_sub_cancel]

end A130119

/-!
# A130122: Primes prime(n) such that 10*prime(n)+prime(n+2) is prime.

The programs for A130122, there is no canonical definition to state claims against.
-/

/-! ## A130122.P6195610541743253673

`p?[∑[A188903(A315801(n))]]`
-/

namespace A130122.P6195610541743253673
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188903 (A315801 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130122.P6195610541743253673

/-! ## A130122.P16145016813150911077

`p?[A326980(A116069(n+1))]`
-/

namespace A130122.P16145016813150911077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326980 (A116069 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130122.P16145016813150911077

/-! ## A130122.P14121829331876736830

`p?[A000196(A264443(n))-2]`
-/

namespace A130122.P14121829331876736830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A264443 n).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130122.P14121829331876736830

/-! ## A130122.P152463636879159791

`p?[A196546(record[A091602(n+1)])]`
-/

namespace A130122.P152463636879159791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091602 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196546 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130122.P152463636879159791

/-! ## A130122.P12109061600178217886

`A006530(A108814(n+1)*A108816(n+1))`
-/

namespace A130122.P12109061600178217886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A108814 (n + 1) * A108816 (n + 1)).toNat

end

end A130122.P12109061600178217886

/-!
# A130123: Infinite lower triangular matrix with 2^k in the right diagonal and the rest zeros. Triangle, T(n,k), n zeros followed by the term 2^k. Triangle by columns, (2^k, 0, 0, 0, ...).

The programs for A130123, the canonical program `A130123.P13186316548061333637` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130123 has offset 0).

The definition of A130123 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130123.P1448090068899143249

`2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130123.P1448090068899143249
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n

end

end A130123.P1448090068899143249

namespace A130123

/-- `2*T(n-1,k-1)` -/
def P1448090068899143249.Spec : Prop :=
  ∀ n, (P1448090068899143249.a n : ℤ) = A130123 n

end A130123

/-! ## A130123.P11020011931631435079

`T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A130123.P11020011931631435079
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A130123.P11020011931631435079

namespace A130123

/-- `T(n-1,k-1)+T(n-1,k-1)` -/
def P11020011931631435079.Spec : Prop :=
  ∀ n, (P11020011931631435079.a n : ℤ) = A130123 n

end A130123

/-! ## A130123.P9603131894067829075

`Δ[2^row(n)]`
-/

namespace A130123.P9603131894067829075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A130123.P9603131894067829075

namespace A130123

/-- `Δ[2^row(n)]` -/
def P9603131894067829075.Spec : Prop :=
  ∀ n, P9603131894067829075.a n = A130123 n

end A130123

/-! ## A130123.P14343064435518393736

`T(n-1,k-1)-floor(-T(n-1,k-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A130123.P14343064435518393736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (-SequenceMachineLib.triUpLeft a n)

end

end A130123.P14343064435518393736

namespace A130123

/-- `T(n-1,k-1)-floor(-T(n-1,k-1))` -/
def P14343064435518393736.Spec : Prop :=
  ∀ n, P14343064435518393736.a n = A130123 n

end A130123

/-! ## A130123.P1169762269640432908

`T(n-1,k-1)/sqrt(1/4)` with `a(0)=1`
-/

namespace A130123.P1169762269640432908
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n / Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A130123.P1169762269640432908

namespace A130123

/-- `T(n-1,k-1)/sqrt(1/4)` -/
def P1169762269640432908.Spec : Prop :=
  ∀ n, P1169762269640432908.a n = (A130123 n : ℝ)

end A130123

/-! ## A130123.P9140748734799586204

`lcm(2^col(n), T(n-1,k-1))` with `a(0)=1`
-/

namespace A130123.P9140748734799586204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm (2 ^ SequenceMachineLib.triCol n) (SequenceMachineLib.triUpLeft a n)

end

end A130123.P9140748734799586204

namespace A130123

/-- `lcm(2^col(n), T(n-1,k-1))` -/
def P9140748734799586204.Spec : Prop :=
  ∀ n, (P9140748734799586204.a n : ℤ) = A130123 n

end A130123

/-! ## A130123.P14730870028178886089

`Δ[2^fp[∑[n+1]]]`
-/

namespace A130123.P14730870028178886089
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A130123.P14730870028178886089

namespace A130123

/-- `Δ[2^fp[∑[n+1]]]` -/
def P14730870028178886089.Spec : Prop :=
  ∀ n, P14730870028178886089.a n = A130123 n

end A130123

/-! ## A130123.P10337779868857752497

`Δ[2^(fp[∑[n]]-1)]`
-/

namespace A130123.P10337779868857752497
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.nth (fun j => n < f2 j) 0 : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130123.P10337779868857752497

namespace A130123

/-- `Δ[2^(fp[∑[n]]-1)]` -/
def P10337779868857752497.Spec : Prop :=
  ∀ n, P10337779868857752497.a n = (A130123 n : ℚ)

end A130123

/-! ## A130123.P16676059754660426717

`Δ[2^fp[∑[n]]]/2`
-/

namespace A130123.P16676059754660426717
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 2

end

end A130123.P16676059754660426717

namespace A130123

/-- `Δ[2^fp[∑[n]]]/2` -/
def P16676059754660426717.Spec : Prop :=
  ∀ n, P16676059754660426717.a n = (A130123 n : ℚ)

end A130123

/-! ## A130123.P6757961650186078073

`Δ[∏[Δ[comp[∑[n+2]]]]]`
-/

namespace A130123.P6757961650186078073
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130123.P6757961650186078073

namespace A130123

/-- `Δ[∏[Δ[comp[∑[n+2]]]]]` -/
def P6757961650186078073.Spec : Prop :=
  ∀ n, P6757961650186078073.a n = A130123 n

end A130123

/-! ## A130123.P7530633652981520828

`and(2^col(n), 2^row(n))`
-/

namespace A130123.P7530633652981520828
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (2 ^ SequenceMachineLib.triCol n) (2 ^ SequenceMachineLib.triRow n)

end

end A130123.P7530633652981520828

namespace A130123

/-- `and(2^col(n), 2^row(n))` -/
def P7530633652981520828.Spec : Prop :=
  ∀ n, (P7530633652981520828.a n : ℤ) = A130123 n

end A130123

/-! ## A130123.P7733156111780932157

`2^col(n)*C(col(n), row(n))`
-/

namespace A130123.P7733156111780932157
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triCol n * Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n)

end

end A130123.P7733156111780932157

namespace A130123

/-- `2^col(n)*C(col(n), row(n))` -/
def P7733156111780932157.Spec : Prop :=
  ∀ n, (P7733156111780932157.a n : ℤ) = A130123 n

end A130123

/-! ## A130123.P12032405453890762975

`2*T(col(n)-1, row(n)-1)` with `a(0)=1`
-/

namespace A130123.P12032405453890762975
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A130123.P12032405453890762975

namespace A130123

/-- `2*T(col(n)-1, row(n)-1)` -/
def P12032405453890762975.Spec : Prop :=
  ∀ n, (P12032405453890762975.a n : ℤ) = A130123 n

end A130123

/-! ## A130123.P13186316548061333637

`ceil(A131436(n+1)/2)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A130123

/-- `ceil(A131436(n+1)/2)` -/
def P13186316548061333637.Spec : Prop :=
  ∀ n, P13186316548061333637.a n = A130123 n

theorem P13186316548061333637.correct : P13186316548061333637.Spec := by
  intro n
  simp only [A130123]

end A130123

/-! ## A130123.P16454414754233073867

`A131577(A127648(n))`
-/

namespace A130123.P16454414754233073867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A127648 n).toNat

end

end A130123.P16454414754233073867

namespace A130123

/-- `A131577(A127648(n))` -/
def P16454414754233073867.Spec : Prop :=
  ∀ n, P16454414754233073867.a n = A130123 n

end A130123

/-! ## A130123.P7587453709893437579

`A008949(n)*A023531(n)`
-/

namespace A130123.P7587453709893437579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008949 n * A023531 n

end

end A130123.P7587453709893437579

namespace A130123

/-- `A008949(n)*A023531(n)` -/
def P7587453709893437579.Spec : Prop :=
  ∀ n, P7587453709893437579.a n = A130123 n

end A130123

/-! ## A130123.P798527835766488348

`A013609(n)*A023531(n)`
-/

namespace A130123.P798527835766488348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n * A023531 n

end

end A130123.P798527835766488348

namespace A130123

/-- `A013609(n)*A023531(n)` -/
def P798527835766488348.Spec : Prop :=
  ∀ n, P798527835766488348.a n = A130123 n

end A130123

/-! ## A130123.P4689089136576198546

`A023531(n)*A038208(n)`
-/

namespace A130123.P4689089136576198546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A038208 n

end

end A130123.P4689089136576198546

namespace A130123

/-- `A023531(n)*A038208(n)` -/
def P4689089136576198546.Spec : Prop :=
  ∀ n, P4689089136576198546.a n = A130123 n

end A130123

/-! ## A130123.P15843484982663161433

`A023531(n)*A038220(n)`
-/

namespace A130123.P15843484982663161433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A038220 n

end

end A130123.P15843484982663161433

namespace A130123

/-- `A023531(n)*A038220(n)` -/
def P15843484982663161433.Spec : Prop :=
  ∀ n, P15843484982663161433.a n = A130123 n

end A130123

/-! ## A130123.P7529633561767276464

`A023531(n)*A182059(n)`
-/

namespace A130123.P7529633561767276464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A182059 n

end

end A130123.P7529633561767276464

namespace A130123

/-- `A023531(n)*A182059(n)` -/
def P7529633561767276464.Spec : Prop :=
  ∀ n, P7529633561767276464.a n = A130123 n

end A130123

/-!
# A130124: Triangle defined by A130123 * A002260, read by rows.

The programs for A130124, the canonical program `A130124.P12732773981545836396` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130124 has offset 1).

The definition of A130124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130124.P12732773981545836396

`2^row(n)*(col(n)+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130124

/-- `2^row(n)*(col(n)+1)` -/
def P12732773981545836396.Spec : Prop :=
  ∀ n, (P12732773981545836396.a n : ℤ) = A130124 (n + 1)

theorem P12732773981545836396.correct : P12732773981545836396.Spec := by
  intro n
  simp only [A130124, Nat.add_sub_cancel]

end A130124

/-! ## A130124.P13737775449627964618

`T(n,k-1)+2^row(n)` with `a(0)=1`
-/

namespace A130124.P13737775449627964618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + 2 ^ SequenceMachineLib.triRow n

end

end A130124.P13737775449627964618

namespace A130124

/-- `T(n,k-1)+2^row(n)` -/
def P13737775449627964618.Spec : Prop :=
  ∀ n, (P13737775449627964618.a n : ℤ) = A130124 (n + 1)

end A130124

/-! ## A130124.P9532011675836852008

`2^row(n)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130124.P9532011675836852008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triRow n + 2 * SequenceMachineLib.triUpLeft a n

end

end A130124.P9532011675836852008

namespace A130124

/-- `2^row(n)+2*T(n-1,k-1)` -/
def P9532011675836852008.Spec : Prop :=
  ∀ n, (P9532011675836852008.a n : ℤ) = A130124 (n + 1)

end A130124

/-! ## A130124.P18178188764943784740

`2^row(n)+T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A130124.P18178188764943784740
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triRow n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A130124.P18178188764943784740

namespace A130124

/-- `2^row(n)+T(n-1,k-1)+T(n-1,k-1)` -/
def P18178188764943784740.Spec : Prop :=
  ∀ n, (P18178188764943784740.a n : ℤ) = A130124 (n + 1)

end A130124

/-! ## A130124.P11974379240027012714

`2^(row(n)+log2(col(n)+1))`
-/

namespace A130124.P11974379240027012714
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ ((SequenceMachineLib.triRow n : ℝ) + Real.logb 2 (SequenceMachineLib.triCol n + 1 : ℝ))

end

end A130124.P11974379240027012714

namespace A130124

/-- `2^(row(n)+log2(col(n)+1))` -/
def P11974379240027012714.Spec : Prop :=
  ∀ n, P11974379240027012714.a n = (A130124 (n + 1) : ℝ)

end A130124

/-! ## A130124.P6917577034975414851

`∑[2*T(n-1,k)]*(col(n)+1)` with `a(0)=1, a(1)=1`
-/

namespace A130124.P6917577034975414851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (SequenceMachineLib.triCol n + 1)

end

end A130124.P6917577034975414851

namespace A130124

/-- `∑[2*T(n-1,k)]*(col(n)+1)` -/
def P6917577034975414851.Spec : Prop :=
  ∀ n, (P6917577034975414851.a n : ℤ) = A130124 (n + 1)

end A130124

/-! ## A130124.P970120944505173867

`(col(n)+1)*∏[char[∑[n+1]]+1]`
-/

namespace A130124.P970120944505173867
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A130124.P970120944505173867

namespace A130124

/-- `(col(n)+1)*∏[char[∑[n+1]]+1]` -/
def P970120944505173867.Spec : Prop :=
  ∀ n, (P970120944505173867.a n : ℤ) = A130124 (n + 1)

end A130124

/-! ## A130124.P4708695132054302920

`(col(n)+1)*T(col(n), T(n-1,k))+2*T(n-1,k)` with `a(0)=1`
-/

namespace A130124.P4708695132054302920
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + 2 * SequenceMachineLib.triUp a n

end

end A130124.P4708695132054302920

namespace A130124

/-- `(col(n)+1)*T(col(n), T(n-1,k))+2*T(n-1,k)` -/
def P4708695132054302920.Spec : Prop :=
  ∀ n, (P4708695132054302920.a n : ℤ) = A130124 (n + 1)

end A130124

/-! ## A130124.P1581291108837726916

`A137688(n)+T(n,k-1)` with `a(0)=1`
-/

namespace A130124.P1581291108837726916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A137688 n + SequenceMachineLib.triLeft a n

end

end A130124.P1581291108837726916

namespace A130124

/-- `A137688(n)+T(n,k-1)` -/
def P1581291108837726916.Spec : Prop :=
  ∀ n, P1581291108837726916.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P2996080337518390141

`A118416(1+n)-T(n,k-1)` with `a(0)=1`
-/

namespace A130124.P2996080337518390141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A118416 (1 + n) - SequenceMachineLib.triLeft a n

end

end A130124.P2996080337518390141

namespace A130124

/-- `A118416(1+n)-T(n,k-1)` -/
def P2996080337518390141.Spec : Prop :=
  ∀ n, P2996080337518390141.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P5782543894748081523

`2^row(n)*A002260(n+1)`
-/

namespace A130124.P5782543894748081523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triRow n : ℤ) * A002260 (n + 1)

end

end A130124.P5782543894748081523

namespace A130124

/-- `2^row(n)*A002260(n+1)` -/
def P5782543894748081523.Spec : Prop :=
  ∀ n, P5782543894748081523.a n = A130124 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5782543894748081523.correct : P5782543894748081523.Spec := by
  intro n
  simp only [A130124, Nat.add_sub_cancel, A130124.P5782543894748081523.a, A130124.P12732773981545836396.a, A002260, A002260.P9170571874073898642.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130124

/-! ## A130124.P14933336199190030298

`A002260(n+1)*A137688(n)`
-/

namespace A130124.P14933336199190030298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A137688 n

end

end A130124.P14933336199190030298

namespace A130124

/-- `A002260(n+1)*A137688(n)` -/
def P14933336199190030298.Spec : Prop :=
  ∀ n, P14933336199190030298.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P15341963915068325347

`(A002262(n)+1)*A137688(n)`
-/

namespace A130124.P15341963915068325347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A137688 n

end

end A130124.P15341963915068325347

namespace A130124

/-- `(A002262(n)+1)*A137688(n)` -/
def P15341963915068325347.Spec : Prop :=
  ∀ n, P15341963915068325347.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P13810377164699198144

`A130453(n+1)*A296612(n)`
-/

namespace A130124.P13810377164699198144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130453 (n + 1) * A296612 n

end

end A130124.P13810377164699198144

namespace A130124

/-- `A130453(n+1)*A296612(n)` -/
def P13810377164699198144.Spec : Prop :=
  ∀ n, P13810377164699198144.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P13147542772268154698

`(A002262(n)+1)*Δ[A007664(n)]`
-/

namespace A130124.P13147542772268154698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * (f1 (n + 1) - f1 n)

end

end A130124.P13147542772268154698

namespace A130124

/-- `(A002262(n)+1)*Δ[A007664(n)]` -/
def P13147542772268154698.Spec : Prop :=
  ∀ n, P13147542772268154698.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P68913567940797192

`A002260(n+1)/2*A140513(n)`
-/

namespace A130124.P68913567940797192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) : ℚ) / 2 * (A140513 n : ℚ)

end

end A130124.P68913567940797192

namespace A130124

/-- `A002260(n+1)/2*A140513(n)` -/
def P68913567940797192.Spec : Prop :=
  ∀ n, P68913567940797192.a n = (A130124 (n + 1) : ℚ)

end A130124

/-! ## A130124.P16866631706246919912

`(A002262(n)+1)*A000079(A003056(n))`
-/

namespace A130124.P16866631706246919912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A000079 (A003056 n).toNat

end

end A130124.P16866631706246919912

namespace A130124

/-- `(A002262(n)+1)*A000079(A003056(n))` -/
def P16866631706246919912.Spec : Prop :=
  ∀ n, P16866631706246919912.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P2290269283023651206

`A002260(n+1)*A011782(A002024(n+1))`
-/

namespace A130124.P2290269283023651206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A011782 (A002024 (n + 1)).toNat

end

end A130124.P2290269283023651206

namespace A130124

/-- `A002260(n+1)*A011782(A002024(n+1))` -/
def P2290269283023651206.Spec : Prop :=
  ∀ n, P2290269283023651206.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P6047428836509121450

`(A002262(n)+1)*A011782(A002024(n+1))`
-/

namespace A130124.P6047428836509121450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A011782 (A002024 (n + 1)).toNat

end

end A130124.P6047428836509121450

namespace A130124

/-- `(A002262(n)+1)*A011782(A002024(n+1))` -/
def P6047428836509121450.Spec : Prop :=
  ∀ n, P6047428836509121450.a n = A130124 (n + 1)

end A130124

/-! ## A130124.P3401314442918043465

`A002260(n+1)*A011782(A003056(n)+1)`
-/

namespace A130124.P3401314442918043465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A011782 (A003056 n + 1).toNat

end

end A130124.P3401314442918043465

namespace A130124

/-- `A002260(n+1)*A011782(A003056(n)+1)` -/
def P3401314442918043465.Spec : Prop :=
  ∀ n, P3401314442918043465.a n = A130124 (n + 1)

end A130124

/-!
# A130125: Triangle defined by A128174 * A130123, read by rows.

The programs for A130125, the canonical program `A130125.P1517128614804781368` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130125 has offset 0).

The definition of A130125 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130125.P1517128614804781368

`2^(col(n)-1)*(1+(-1)^(row(n)-col(n)))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130125

/-- `2^(col(n)-1)*(1+(-1)^(row(n)-col(n)))` -/
def P1517128614804781368.Spec : Prop :=
  ∀ n, P1517128614804781368.a n = (A130125 n : ℚ)

end A130125

/-! ## A130125.P16307742514712648040

`gcd(2*T(n-1,k-1), T(n-2,k))` with `a(0)=1`
-/

namespace A130125.P16307742514712648040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (2 * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2 a n)

end

end A130125.P16307742514712648040

namespace A130125

/-- `gcd(2*T(n-1,k-1), T(n-2,k))` -/
def P16307742514712648040.Spec : Prop :=
  ∀ n, (P16307742514712648040.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P1045309423728141844

`or(2*T(n-1,k-1), T(n-2,k))` with `a(0)=1`
-/

namespace A130125.P1045309423728141844
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2 a n)

end

end A130125.P1045309423728141844

namespace A130125

/-- `or(2*T(n-1,k-1), T(n-2,k))` -/
def P1045309423728141844.Spec : Prop :=
  ∀ n, (P1045309423728141844.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P11903188850438785150

`2^col(n)-T(n-1,k)` with `a(0)=1`
-/

namespace A130125.P11903188850438785150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triUp a n

end

end A130125.P11903188850438785150

namespace A130125

/-- `2^col(n)-T(n-1,k)` -/
def P11903188850438785150.Spec : Prop :=
  ∀ n, P11903188850438785150.a n = A130125 n

end A130125

/-! ## A130125.P7391313556874879465

`xor(2^col(n), T(n-1,k))` with `a(0)=1`
-/

namespace A130125.P7391313556874879465
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (2 ^ SequenceMachineLib.triCol n) (SequenceMachineLib.triUp a n)

end

end A130125.P7391313556874879465

namespace A130125

/-- `xor(2^col(n), T(n-1,k))` -/
def P7391313556874879465.Spec : Prop :=
  ∀ n, (P7391313556874879465.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P13076835901172229469

`T(n-2,k)*T(n-2,k)+(2-T(n-1,k+1))*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P13076835901172229469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n * SequenceMachineLib.triUp2 a n + (2 - SequenceMachineLib.triUpRight a n) * SequenceMachineLib.triUpLeft a n

end

end A130125.P13076835901172229469

namespace A130125

/-- `T(n-2,k)*T(n-2,k)+(2-T(n-1,k+1))*T(n-1,k-1)` -/
def P13076835901172229469.Spec : Prop :=
  ∀ n, P13076835901172229469.a n = A130125 n

end A130125

/-! ## A130125.P8120777378603702236

`T(n-2,k)*T(n-2,k)-(T(n-1,k+1)-2)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P8120777378603702236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n * SequenceMachineLib.triUp2 a n - (SequenceMachineLib.triUpRight a n - 2) * SequenceMachineLib.triUpLeft a n

end

end A130125.P8120777378603702236

namespace A130125

/-- `T(n-2,k)*T(n-2,k)-(T(n-1,k+1)-2)*T(n-1,k-1)` -/
def P8120777378603702236.Spec : Prop :=
  ∀ n, P8120777378603702236.a n = A130125 n

end A130125

/-! ## A130125.P16725937891394141444

`T(T(n-1,k), T(n-1,k+1)-2)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P16725937891394141444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) - 2) + 2 * SequenceMachineLib.triUpLeft a n

end

end A130125.P16725937891394141444

namespace A130125

/-- `T(T(n-1,k), T(n-1,k+1)-2)+2*T(n-1,k-1)` -/
def P16725937891394141444.Spec : Prop :=
  ∀ n, (P16725937891394141444.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P2747504979462172182

`T(T(n-1,k-1), T(n-1,k+1)-2)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P2747504979462172182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) - 2) + 2 * SequenceMachineLib.triUpLeft a n

end

end A130125.P2747504979462172182

namespace A130125

/-- `T(T(n-1,k-1), T(n-1,k+1)-2)+2*T(n-1,k-1)` -/
def P2747504979462172182.Spec : Prop :=
  ∀ n, (P2747504979462172182.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P12099374626087909792

`T(T(n-1,k), T(n-1,k-1)-T(n-1,k))+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P12099374626087909792
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) + 2 * SequenceMachineLib.triUpLeft a n

end

end A130125.P12099374626087909792

namespace A130125

/-- `T(T(n-1,k), T(n-1,k-1)-T(n-1,k))+2*T(n-1,k-1)` -/
def P12099374626087909792.Spec : Prop :=
  ∀ n, (P12099374626087909792.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P2875641710869626850

`T(n-2,k)+(1-T(n-2,k))*(2*T(n-1,k-1)-T(n-2,k))` with `a(0)=1`
-/

namespace A130125.P2875641710869626850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + (1 - SequenceMachineLib.triUp2 a n) * (2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n)

end

end A130125.P2875641710869626850

namespace A130125

/-- `T(n-2,k)+(1-T(n-2,k))*(2*T(n-1,k-1)-T(n-2,k))` -/
def P2875641710869626850.Spec : Prop :=
  ∀ n, P2875641710869626850.a n = A130125 n

end A130125

/-! ## A130125.P6403853293805005384

`2*T(n-1,k-1)-(2*T(n-1,k-1)-T(n-2,k))*T(n-2,k)` with `a(0)=1`
-/

namespace A130125.P6403853293805005384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n) * SequenceMachineLib.triUp2 a n

end

end A130125.P6403853293805005384

namespace A130125

/-- `2*T(n-1,k-1)-(2*T(n-1,k-1)-T(n-2,k))*T(n-2,k)` -/
def P6403853293805005384.Spec : Prop :=
  ∀ n, P6403853293805005384.a n = A130125 n

end A130125

/-! ## A130125.P406834014852892114

`T(T(n-1,k), 2*(T(n-1,k-1)+T(n-1,k)))+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P406834014852892114
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) : ℤ) + 2 * SequenceMachineLib.triUpLeft a n

end

end A130125.P406834014852892114

namespace A130125

/-- `T(T(n-1,k), 2*(T(n-1,k-1)+T(n-1,k)))+2*T(n-1,k-1)` -/
def P406834014852892114.Spec : Prop :=
  ∀ n, (P406834014852892114.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P18309260330644010799

`T(T(n-1,k-1), T(n-1,k)-T(n-1,k-1))-(T(n-1,k)-2)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P18309260330644010799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) - (SequenceMachineLib.triUp a n - 2) * SequenceMachineLib.triUpLeft a n

end

end A130125.P18309260330644010799

namespace A130125

/-- `T(T(n-1,k-1), T(n-1,k)-T(n-1,k-1))-(T(n-1,k)-2)*T(n-1,k-1)` -/
def P18309260330644010799.Spec : Prop :=
  ∀ n, P18309260330644010799.a n = A130125 n

end A130125

/-! ## A130125.P2305277063199048637

`T(row(n)-2, col(n)*row(n))+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A130125.P2305277063199048637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n * SequenceMachineLib.triRow n : ℤ) + 2 * SequenceMachineLib.triUpLeft a n

end

end A130125.P2305277063199048637

namespace A130125

/-- `T(row(n)-2, col(n)*row(n))+2*T(n-1,k-1)` -/
def P2305277063199048637.Spec : Prop :=
  ∀ n, (P2305277063199048637.a n : ℤ) = A130125 n

end A130125

/-! ## A130125.P17852879652556337111

`A131577(A128179(n+1))`
-/

namespace A130125.P17852879652556337111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A128179 (n + 1)).toNat

end

end A130125.P17852879652556337111

namespace A130125

/-- `A131577(A128179(n+1))` -/
def P17852879652556337111.Spec : Prop :=
  ∀ n, P17852879652556337111.a n = A130125 n

end A130125

/-! ## A130125.P3347408104639458243

`A131575(A131225(n+1))`
-/

namespace A130125.P3347408104639458243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 (A131225 (n + 1)).toNat

end

end A130125.P3347408104639458243

namespace A130125

/-- `A131575(A131225(n+1))` -/
def P3347408104639458243.Spec : Prop :=
  ∀ n, P3347408104639458243.a n = A130125 n

end A130125

/-! ## A130125.P18155252784371776567

`A131572(A133728(n+1))`
-/

namespace A130125.P18155252784371776567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A133728 (n + 1)).toNat

end

end A130125.P18155252784371776567

namespace A130125

/-- `A131572(A133728(n+1))` -/
def P18155252784371776567.Spec : Prop :=
  ∀ n, P18155252784371776567.a n = A130125 n

end A130125

/-! ## A130125.P17624485071350126007

`A053117(n)/A130777(n)`
-/

namespace A130125.P17624485071350126007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053117 n : ℚ) / (A130777 n : ℚ)

end

end A130125.P17624485071350126007

namespace A130125

/-- `A053117(n)/A130777(n)` -/
def P17624485071350126007.Spec : Prop :=
  ∀ n, P17624485071350126007.a n = (A130125 n : ℚ)

end A130125

/-! ## A130125.P4188947868046719326

`A134352(n)/A130321(n)`
-/

namespace A130125.P4188947868046719326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134352 n : ℚ) / (A130321 n : ℚ)

end

end A130125.P4188947868046719326

namespace A130125

/-- `A134352(n)/A130321(n)` -/
def P4188947868046719326.Spec : Prop :=
  ∀ n, P4188947868046719326.a n = (A130125 n : ℚ)

end A130125

/-!
# A130126: Number of partitions of n in which each even part has odd multiplicity.

The programs for A130126, there is no canonical definition to state claims against.
-/

/-! ## A130126.P11424365760450055032

`A118759(A046682(n))+A116680(n)`
-/

namespace A130126.P11424365760450055032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A046682 n).toNat + A116680 n

end

end A130126.P11424365760450055032

/-! ## A130126.P13571636909492328753

`A316495(A305630(n))`
-/

namespace A130126.P13571636909492328753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316495 (A305630 n).toNat

end

end A130126.P13571636909492328753

/-! ## A130126.P6105684542539338017

`A327534(∑[A277579(n)])`
-/

namespace A130126.P6105684542539338017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327534 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A130126.P6105684542539338017

/-! ## A130126.P3136986126317478584

`A112318(A325856(n)+A116680(n))`
-/

namespace A130126.P3136986126317478584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112318 (A325856 n + A116680 n).toNat

end

end A130126.P3136986126317478584

/-!
# A130127: Triangle defined by A000012 * A130125, read by rows.

The programs for A130127, the canonical program `A130127.P7684455108122293938` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130127 has offset 1).

The definition of A130127 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130127.P6547394759209855433

`2^col(n)+T(n-2,k)` with `a(0)=1`
-/

namespace A130127.P6547394759209855433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triCol n + SequenceMachineLib.triUp2 a n

end

end A130127.P6547394759209855433

namespace A130127

/-- `2^col(n)+T(n-2,k)` -/
def P6547394759209855433.Spec : Prop :=
  ∀ n, (P6547394759209855433.a n : ℤ) = A130127 (n + 1)

end A130127

/-! ## A130127.P8207613123541647701

`2^col(n)*floor(1/2+(row(n)-col(n)+1)/2)`
-/

namespace A130127.P8207613123541647701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * ⌊(1 : ℚ) / 2 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ) / 2⌋

end

end A130127.P8207613123541647701

namespace A130127

/-- `2^col(n)*floor(1/2+(row(n)-col(n)+1)/2)` -/
def P8207613123541647701.Spec : Prop :=
  ∀ n, P8207613123541647701.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P8088604875901184383

`T(n-1,k)+2^(col(n)-1)*(1+(-1)^(row(n)-col(n)))` with `a(0)=1`
-/

namespace A130127.P8088604875901184383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ) * (1 + (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))

end

end A130127.P8088604875901184383

namespace A130127

/-- `T(n-1,k)+2^(col(n)-1)*(1+(-1)^(row(n)-col(n)))` -/
def P8088604875901184383.Spec : Prop :=
  ∀ n, P8088604875901184383.a n = (A130127 (n + 1) : ℚ)

end A130127

/-! ## A130127.P15259591399510454912

`A130125(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A130127.P15259591399510454912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130125 n + SequenceMachineLib.triUp a n

end

end A130127.P15259591399510454912

namespace A130127

/-- `A130125(n)+T(n-1,k)` -/
def P15259591399510454912.Spec : Prop :=
  ∀ n, P15259591399510454912.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P7348646784106209869

`A059268(n)+T(n-2,k)` with `a(0)=1`
-/

namespace A130127.P7348646784106209869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A059268 n + SequenceMachineLib.triUp2 a n

end

end A130127.P7348646784106209869

namespace A130127

/-- `A059268(n)+T(n-2,k)` -/
def P7348646784106209869.Spec : Prop :=
  ∀ n, P7348646784106209869.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P969280389121865056

`2^col(n)*A008619(row(n)-col(n))`
-/

namespace A130127.P969280389121865056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A008619 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A130127.P969280389121865056

namespace A130127

/-- `2^col(n)*A008619(row(n)-col(n))` -/
def P969280389121865056.Spec : Prop :=
  ∀ n, P969280389121865056.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P7684455108122293938

`A059268(n)*A115514(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A130127

/-- `A059268(n)*A115514(n+1)` -/
def P7684455108122293938.Spec : Prop :=
  ∀ n, P7684455108122293938.a n = A130127 (n + 1)

theorem P7684455108122293938.correct : P7684455108122293938.Spec := by
  intro n
  simp only [A130127, Nat.add_sub_cancel]

end A130127

/-! ## A130127.P15779862949045831729

`A008619(A025581(n))*A059268(n)`
-/

namespace A130127.P15779862949045831729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A025581 n).toNat * A059268 n

end

end A130127.P15779862949045831729

namespace A130127

/-- `A008619(A025581(n))*A059268(n)` -/
def P15779862949045831729.Spec : Prop :=
  ∀ n, P15779862949045831729.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P11184082077420796061

`A008621(A099375(n))*A059268(n)`
-/

namespace A130127.P11184082077420796061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A099375 n).toNat * A059268 n

end

end A130127.P11184082077420796061

namespace A130127

/-- `A008621(A099375(n))*A059268(n)` -/
def P11184082077420796061.Spec : Prop :=
  ∀ n, P11184082077420796061.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P13171748339564651837

`A059268(n)*A065033(A004736(n+1))`
-/

namespace A130127.P13171748339564651837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A065033 (A004736 (n + 1)).toNat

end

end A130127.P13171748339564651837

namespace A130127

/-- `A059268(n)*A065033(A004736(n+1))` -/
def P13171748339564651837.Spec : Prop :=
  ∀ n, P13171748339564651837.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P8996468378501745029

`A004526(A004736(n+1)+1)*A059268(n)`
-/

namespace A130127.P8996468378501745029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A004736 (n + 1) + 1).toNat * A059268 n

end

end A130127.P8996468378501745029

namespace A130127

/-- `A004526(A004736(n+1)+1)*A059268(n)` -/
def P8996468378501745029.Spec : Prop :=
  ∀ n, P8996468378501745029.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P9795174793017897175

`A000079(A002262(n))*A008619(A025581(n))`
-/

namespace A130127.P9795174793017897175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A008619 (A025581 n).toNat

end

end A130127.P9795174793017897175

namespace A130127

/-- `A000079(A002262(n))*A008619(A025581(n))` -/
def P9795174793017897175.Spec : Prop :=
  ∀ n, P9795174793017897175.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P15296098027668664493

`A004526(A004736(A014132(n+1)))*A059268(n)`
-/

namespace A130127.P15296098027668664493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A004736 (A014132 (n + 1)).toNat).toNat * A059268 n

end

end A130127.P15296098027668664493

namespace A130127

/-- `A004526(A004736(A014132(n+1)))*A059268(n)` -/
def P15296098027668664493.Spec : Prop :=
  ∀ n, P15296098027668664493.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P4142112043121346135

`A059268(n)*A130260(A104762(n+1))`
-/

namespace A130127.P4142112043121346135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A130260 (A104762 (n + 1)).toNat

end

end A130127.P4142112043121346135

namespace A130127

/-- `A059268(n)*A130260(A104762(n+1))` -/
def P4142112043121346135.Spec : Prop :=
  ∀ n, P4142112043121346135.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P7081836933742251804

`A059268(n)*A174273(A130321(n))`
-/

namespace A130127.P7081836933742251804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A174273 (A130321 n).toNat

end

end A130127.P7081836933742251804

namespace A130127

/-- `A059268(n)*A174273(A130321(n))` -/
def P7081836933742251804.Spec : Prop :=
  ∀ n, P7081836933742251804.a n = A130127 (n + 1)

end A130127

/-! ## A130127.P16568231317923478478

`A038548(A130321(n))*A130321(A061579(n))`
-/

namespace A130127.P16568231317923478478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (A130321 n).toNat * A130321 (A061579 n).toNat

end

end A130127.P16568231317923478478

namespace A130127

/-- `A038548(A130321(n))*A130321(A061579(n))` -/
def P16568231317923478478.Spec : Prop :=
  ∀ n, P16568231317923478478.a n = A130127 (n + 1)

end A130127

/-!
# A130128: Triangle read by rows: T(n,k) = (n - k + 1)*2^(k-1).

The programs for A130128, the canonical program `A130128.P2091435836989935423` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130128 has offset 1).

The definition of A130128 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-col(n)+1)*2^col(n)` (program `A130128.P2091435836989935423`, by `A130128.P2091435836989935423.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130128.P2091435836989935423

`(row(n)-col(n)+1)*2^col(n)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130128

/-- `(row(n)-col(n)+1)*2^col(n)` -/
def P2091435836989935423.Spec : Prop :=
  ∀ n, P2091435836989935423.a n = A130128 (n + 1)

theorem P2091435836989935423.correct : P2091435836989935423.Spec := by
  intro n
  simp only [A130128, Nat.add_sub_cancel]

end A130128

/-! ## A130128.P13340149826601829865

`(row(n)+1-(col(n)+1)+1)*2^col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A130128.P13340149826601829865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) + 1) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A130128.P13340149826601829865

namespace A130128

/-- `(row(n)+1-(col(n)+1)+1)*2^col(n)` -/
def P13340149826601829865.Spec : Prop :=
  ∀ n, P13340149826601829865.a n = A130128 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13340149826601829865.correct : P13340149826601829865.Spec := by
  intro n
  simp only [A130128, Nat.add_sub_cancel, A130128.P13340149826601829865.a, A130128.P2091435836989935423.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130128

/-! ## A130128.P12198998218390311625

`2^col(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P12198998218390311625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triCol n + SequenceMachineLib.triUp a n

end

end A130128.P12198998218390311625

namespace A130128

/-- `2^col(n)+T(n-1,k)` -/
def P12198998218390311625.Spec : Prop :=
  ∀ n, (P12198998218390311625.a n : ℤ) = A130128 (n + 1)

end A130128

/-! ## A130128.P10420659846163185761

`(row(n)+1-col(n))*2^col(n)`
-/

namespace A130128.P10420659846163185761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A130128.P10420659846163185761

namespace A130128

/-- `(row(n)+1-col(n))*2^col(n)` -/
def P10420659846163185761.Spec : Prop :=
  ∀ n, P10420659846163185761.a n = A130128 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10420659846163185761.correct : P10420659846163185761.Spec := by
  intro n
  simp only [A130128, Nat.add_sub_cancel, A130128.P10420659846163185761.a, A130128.P2091435836989935423.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130128

/-! ## A130128.P4670106337492703867

`(row(n)-(col(n)-1))*2^col(n)`
-/

namespace A130128.P4670106337492703867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - ((SequenceMachineLib.triCol n : ℤ) - 1)) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A130128.P4670106337492703867

namespace A130128

/-- `(row(n)-(col(n)-1))*2^col(n)` -/
def P4670106337492703867.Spec : Prop :=
  ∀ n, P4670106337492703867.a n = A130128 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4670106337492703867.correct : P4670106337492703867.Spec := by
  intro n
  simp only [A130128, Nat.add_sub_cancel, A130128.P4670106337492703867.a, A130128.P2091435836989935423.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130128

/-! ## A130128.P7998156391157518545

`T(n-1,k)+round(sqrt((2*(T(n-1,k-1)-T(n-2,k-1)))²+1))` with `a(0)=1`
-/

namespace A130128.P7998156391157518545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.roundAway (Real.sqrt ((2 * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n)) ^ 2 + 1 : ℝ))

end

end A130128.P7998156391157518545

namespace A130128

/-- `T(n-1,k)+round(sqrt((2*(T(n-1,k-1)-T(n-2,k-1)))²+1))` -/
def P7998156391157518545.Spec : Prop :=
  ∀ n, P7998156391157518545.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P471039958345063129

`T(col(n), col(n)-T(T(n-1,k+1), 2*T(n-1,k)))+T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P471039958345063129
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) : ℕ) : ℤ)) + SequenceMachineLib.triUp a n

end

end A130128.P471039958345063129

namespace A130128

/-- `T(col(n), col(n)-T(T(n-1,k+1), 2*T(n-1,k)))+T(n-1,k)` -/
def P471039958345063129.Spec : Prop :=
  ∀ n, (P471039958345063129.a n : ℤ) = A130128 (n + 1)

end A130128

/-! ## A130128.P1004590095882403367

`T(col(n), col(n)-T(T(n-1,k), 2*T(n-1,k)))+T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P1004590095882403367
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) : ℕ) : ℤ)) + SequenceMachineLib.triUp a n

end

end A130128.P1004590095882403367

namespace A130128

/-- `T(col(n), col(n)-T(T(n-1,k), 2*T(n-1,k)))+T(n-1,k)` -/
def P1004590095882403367.Spec : Prop :=
  ∀ n, (P1004590095882403367.a n : ℤ) = A130128 (n + 1)

end A130128

/-! ## A130128.P14096343029091263875

`T(col(n), col(n)-T(T(n-1,k+1), T(n-1,k)+T(n-1,k+1)))+T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P14096343029091263875
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n : ℤ) : ℕ) : ℤ)) + SequenceMachineLib.triUp a n

end

end A130128.P14096343029091263875

namespace A130128

/-- `T(col(n), col(n)-T(T(n-1,k+1), T(n-1,k)+T(n-1,k+1)))+T(n-1,k)` -/
def P14096343029091263875.Spec : Prop :=
  ∀ n, (P14096343029091263875.a n : ℤ) = A130128 (n + 1)

end A130128

/-! ## A130128.P11267381757797214283

`T(col(n), col(n)-T(col(n)-row(n), T(n-1,k)))+T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P11267381757797214283
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) : ℕ) : ℤ)) + SequenceMachineLib.triUp a n

end

end A130128.P11267381757797214283

namespace A130128

/-- `T(col(n), col(n)-T(col(n)-row(n), T(n-1,k)))+T(n-1,k)` -/
def P11267381757797214283.Spec : Prop :=
  ∀ n, (P11267381757797214283.a n : ℤ) = A130128 (n + 1)

end A130128

/-! ## A130128.P10673658321551526584

`A059268(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P10673658321551526584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A059268 n + SequenceMachineLib.triUp a n

end

end A130128.P10673658321551526584

namespace A130128

/-- `A059268(n)+T(n-1,k)` -/
def P10673658321551526584.Spec : Prop :=
  ∀ n, P10673658321551526584.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P1531652849392256063

`A135764(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A130128.P1531652849392256063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A135764 (n + 1) - SequenceMachineLib.triUp a n

end

end A130128.P1531652849392256063

namespace A130128

/-- `A135764(n+1)-T(n-1,k)` -/
def P1531652849392256063.Spec : Prop :=
  ∀ n, P1531652849392256063.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P2535142902205824490

`(row(n)+1-col(n))*A000079(col(n))`
-/

namespace A130128.P2535142902205824490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * A000079 (SequenceMachineLib.triCol n)

end

end A130128.P2535142902205824490

namespace A130128

/-- `(row(n)+1-col(n))*A000079(col(n))` -/
def P2535142902205824490.Spec : Prop :=
  ∀ n, P2535142902205824490.a n = A130128 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2535142902205824490.correct : P2535142902205824490.Spec := by
  intro n
  simp only [A130128, Nat.add_sub_cancel, A130128.P2535142902205824490.a, A130128.P2091435836989935423.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130128

/-! ## A130128.P37793916249686784

`(row(n)-col(n)+1)*A011782(col(n)+1)`
-/

namespace A130128.P37793916249686784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * A011782 (SequenceMachineLib.triCol n + 1)

end

end A130128.P37793916249686784

namespace A130128

/-- `(row(n)-col(n)+1)*A011782(col(n)+1)` -/
def P37793916249686784.Spec : Prop :=
  ∀ n, P37793916249686784.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P12382566472116718112

`A004736(n+1)*A059268(n)`
-/

namespace A130128.P12382566472116718112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A059268 n

end

end A130128.P12382566472116718112

namespace A130128

/-- `A004736(n+1)*A059268(n)` -/
def P12382566472116718112.Spec : Prop :=
  ∀ n, P12382566472116718112.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P13613578824173727266

`(A025581(n)+1)*A059268(n)`
-/

namespace A130128.P13613578824173727266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025581 n + 1) * A059268 n

end

end A130128.P13613578824173727266

namespace A130128

/-- `(A025581(n)+1)*A059268(n)` -/
def P13613578824173727266.Spec : Prop :=
  ∀ n, P13613578824173727266.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P1446541402844456691

`A143595(n+1)*A232089(n)`
-/

namespace A130128.P1446541402844456691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143595 (n + 1) * A232089 n

end

end A130128.P1446541402844456691

namespace A130128

/-- `A143595(n+1)*A232089(n)` -/
def P1446541402844456691.Spec : Prop :=
  ∀ n, P1446541402844456691.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P12312016336519685692

`A238303(n)*A357213(n+1)`
-/

namespace A130128.P12312016336519685692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238303 n * A357213 (n + 1)

end

end A130128.P12312016336519685692

namespace A130128

/-- `A238303(n)*A357213(n+1)` -/
def P12312016336519685692.Spec : Prop :=
  ∀ n, P12312016336519685692.a n = A130128 (n + 1)

end A130128

/-! ## A130128.P958091001813805930

`(A135764(n+1)+A059268(n))/2`
-/

namespace A130128.P958091001813805930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135764 (n + 1) + A059268 n : ℚ) / 2

end

end A130128.P958091001813805930

namespace A130128

/-- `(A135764(n+1)+A059268(n))/2` -/
def P958091001813805930.Spec : Prop :=
  ∀ n, P958091001813805930.a n = (A130128 (n + 1) : ℚ)

end A130128

/-! ## A130128.P294690510085961293

`A212012(n+1)/2*A059268(n)`
-/

namespace A130128.P294690510085961293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212012 (n + 1) : ℚ) / 2 * (A059268 n : ℚ)

end

end A130128.P294690510085961293

namespace A130128

/-- `A212012(n+1)/2*A059268(n)` -/
def P294690510085961293.Spec : Prop :=
  ∀ n, P294690510085961293.a n = (A130128 (n + 1) : ℚ)

end A130128

/-!
# A130129: a(n) = (3*n+1)*2^n.

The programs for A130129, the canonical program `A130129.P11653450629785786375` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130129 has offset 0).

The definition of A130129 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*n+1)*2^n` (program `A130129.P11653450629785786375`, by `A130129.P11653450629785786375.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130129.P16084722297921320620

`ogf((1+4x)/(1-4x+4x^2))`
-/

namespace A130129.P16084722297921320620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -4, 4] n

end

end A130129.P16084722297921320620

namespace A130129

/-- `ogf((1+4x)/(1-4x+4x^2))` -/
def P16084722297921320620.Spec : Prop :=
  ∀ n, P16084722297921320620.a n = A130129 n

/-- Found by the tactic `generating_function`. -/
theorem P16084722297921320620.correct : P16084722297921320620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130129, Nat.add_sub_cancel, A130129.P16084722297921320620.a, A130129.P11653450629785786375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A130129

/-! ## A130129.P15972518367349299231

`2^n*(3*n+1)`
-/

namespace A130129.P15972518367349299231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (3 * n + 1)

end

end A130129.P15972518367349299231

namespace A130129

/-- `2^n*(3*n+1)` -/
def P15972518367349299231.Spec : Prop :=
  ∀ n, (P15972518367349299231.a n : ℤ) = A130129 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15972518367349299231.correct : P15972518367349299231.Spec := by
  intro n
  simp only [A130129, Nat.add_sub_cancel, A130129.P15972518367349299231.a, A130129.P11653450629785786375.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130129

/-! ## A130129.P11653450629785786375

`(3*n+1)*2^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130129

/-- `(3*n+1)*2^n` -/
def P11653450629785786375.Spec : Prop :=
  ∀ n, (P11653450629785786375.a n : ℤ) = A130129 n

theorem P11653450629785786375.correct : P11653450629785786375.Spec := by
  intro n
  simp only [A130129]

end A130129

/-! ## A130129.P4711849670859648082

`4*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=8`
-/

namespace A130129.P4711849670859648082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  4 * (a (n - 1) - a (n - 2))

end

end A130129.P4711849670859648082

namespace A130129

/-- `4*(a(n-1)-a(n-2))` -/
def P4711849670859648082.Spec : Prop :=
  ∀ n, P4711849670859648082.a n = A130129 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4711849670859648082.correct : P4711849670859648082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A130129, Nat.add_sub_cancel, A130129.P4711849670859648082.a, A130129.P11653450629785786375.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A130129, Nat.add_sub_cancel, A130129.P4711849670859648082.a, A130129.P11653450629785786375.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A130129

/-! ## A130129.P4895947320460891748

`A058582(2*n)`
-/

namespace A130129.P4895947320460891748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058582 (2 * n)

end

end A130129.P4895947320460891748

namespace A130129

/-- `A058582(2*n)` -/
def P4895947320460891748.Spec : Prop :=
  ∀ n, P4895947320460891748.a n = A130129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4895947320460891748.correct : P4895947320460891748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130129] [A130129.P4895947320460891748.a, A130129.P11653450629785786375.a] [A058582, A058582.P7890681402605512508.a]

end A130129

/-! ## A130129.P12959824767633600333

`∑[A066373(n+2)]-1`
-/

namespace A130129.P12959824767633600333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066373 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A130129.P12959824767633600333

namespace A130129

/-- `∑[A066373(n+2)]-1` -/
def P12959824767633600333.Spec : Prop :=
  ∀ n, P12959824767633600333.a n = A130129 n

end A130129

/-! ## A130129.P5858385729729375764

`record[(n+1)*A077958(n)]`
-/

namespace A130129.P5858385729729375764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A077958 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130129.P5858385729729375764

namespace A130129

/-- `record[(n+1)*A077958(n)]` -/
def P5858385729729375764.Spec : Prop :=
  ∀ n, P5858385729729375764.a n = A130129 n

end A130129

/-! ## A130129.P17269930173876740719

`record[(n+1)*A078029(n)]`
-/

namespace A130129.P17269930173876740719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A078029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130129.P17269930173876740719

namespace A130129

/-- `record[(n+1)*A078029(n)]` -/
def P17269930173876740719.Spec : Prop :=
  ∀ n, P17269930173876740719.a n = A130129 n

end A130129

/-! ## A130129.P17218643262782073835

`∑[∑[A098156(n+1)]]-1`
-/

namespace A130129.P17218643262782073835
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098156 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A130129.P17218643262782073835

namespace A130129

/-- `∑[∑[A098156(n+1)]]-1` -/
def P17218643262782073835.Spec : Prop :=
  ∀ n, P17218643262782073835.a n = A130129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17218643262782073835.correct : P17218643262782073835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130129] [A130129.P17218643262782073835.f2, A130129.P17218643262782073835.f1, A130129.P17218643262782073835.a, A130129.P11653450629785786375.a] [A098156, A098156.P10348490731476923558.a]

end A130129

/-! ## A130129.P1405452998600725020

`A053565(n+1)+2^(n+1)`
-/

namespace A130129.P1405452998600725020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053565 (n + 1) + (2 ^ (n + 1) : ℤ)

end

end A130129.P1405452998600725020

namespace A130129

/-- `A053565(n+1)+2^(n+1)` -/
def P1405452998600725020.Spec : Prop :=
  ∀ n, P1405452998600725020.a n = A130129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1405452998600725020.correct : P1405452998600725020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130129] [A130129.P1405452998600725020.a, A130129.P11653450629785786375.a] [A053565, A053565.P12410230277436198160.a]

end A130129

/-! ## A130129.P12287011361666347178

`A167667(n+1)-2^(n+1)`
-/

namespace A130129.P12287011361666347178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167667 (n + 1) - (2 ^ (n + 1) : ℤ)

end

end A130129.P12287011361666347178

namespace A130129

/-- `A167667(n+1)-2^(n+1)` -/
def P12287011361666347178.Spec : Prop :=
  ∀ n, P12287011361666347178.a n = A130129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12287011361666347178.correct : P12287011361666347178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130129] [A130129.P12287011361666347178.a, A130129.P11653450629785786375.a] [A167667, A167667.P4266764128492986020.a]

end A130129

/-! ## A130129.P15943973842513914324

`A053220(n+2)-2^(n+2)`
-/

namespace A130129.P15943973842513914324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053220 (n + 2) - (2 ^ (n + 2) : ℤ)

end

end A130129.P15943973842513914324

namespace A130129

/-- `A053220(n+2)-2^(n+2)` -/
def P15943973842513914324.Spec : Prop :=
  ∀ n, P15943973842513914324.a n = A130129 n

end A130129

/-! ## A130129.P5430256026355797403

`A084858(n+2)-2^(n+3)`
-/

namespace A130129.P5430256026355797403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084858 (n + 2) - (2 ^ (n + 3) : ℤ)

end

end A130129.P5430256026355797403

namespace A130129

/-- `A084858(n+2)-2^(n+3)` -/
def P5430256026355797403.Spec : Prop :=
  ∀ n, P5430256026355797403.a n = A130129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5430256026355797403.correct : P5430256026355797403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130129] [A130129.P5430256026355797403.a, A130129.P11653450629785786375.a] [A084858, A084858.P6395500371567663106.a]

end A130129

/-! ## A130129.P1282683320134339617

`A007283(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A130129.P1282683320134339617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007283 n + 2 * a (n - 1)

end

end A130129.P1282683320134339617

namespace A130129

/-- `A007283(n)+2*a(n-1)` -/
def P1282683320134339617.Spec : Prop :=
  ∀ n, P1282683320134339617.a n = A130129 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P1282683320134339617.correct : P1282683320134339617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A130129, Nat.add_sub_cancel, A130129.P1282683320134339617.a, A130129.P11653450629785786375.a, A007283, A007283.P7218590649391847614.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A130129, Nat.add_sub_cancel, A130129.P1282683320134339617.a, A130129.P11653450629785786375.a, A007283, A007283.P7218590649391847614.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A130129

/-! ## A130129.P8182424523010300550

`A251687(A062545(n))`
-/

namespace A130129.P8182424523010300550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251687 (A062545 n).toNat

end

end A130129.P8182424523010300550

namespace A130129

/-- `A251687(A062545(n))` -/
def P8182424523010300550.Spec : Prop :=
  ∀ n, P8182424523010300550.a n = A130129 n

end A130129

/-! ## A130129.P16622810759878649340

`A048477(n)+A000225(n)`
-/

namespace A130129.P16622810759878649340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048477 n + A000225 n

end

end A130129.P16622810759878649340

namespace A130129

/-- `A048477(n)+A000225(n)` -/
def P16622810759878649340.Spec : Prop :=
  ∀ n, P16622810759878649340.a n = A130129 n

/-- Found by the tactic `unfold_references`. -/
theorem P16622810759878649340.correct : P16622810759878649340.Spec := by
  intro n
  simp only [A130129, Nat.add_sub_cancel, A130129.P16622810759878649340.a, A130129.P11653450629785786375.a, A000225, A000225.P6535533121115206393.a, A048477, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130129

/-! ## A130129.P8778774666940922401

`A036289(n)+A014480(n)`
-/

namespace A130129.P8778774666940922401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n + A014480 n

end

end A130129.P8778774666940922401

namespace A130129

/-- `A036289(n)+A014480(n)` -/
def P8778774666940922401.Spec : Prop :=
  ∀ n, P8778774666940922401.a n = A130129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8778774666940922401.correct : P8778774666940922401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130129] [A130129.P8778774666940922401.a, A130129.P11653450629785786375.a] [A014480, A014480.P10023141099273982588.a, A036289, A036289.P13525419631139213940.a]

end A130129

/-! ## A130129.P6638212262710022617

`A003261(n+1)+A000337(n)`
-/

namespace A130129.P6638212262710022617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003261 (n + 1) + A000337 n

end

end A130129.P6638212262710022617

namespace A130129

/-- `A003261(n+1)+A000337(n)` -/
def P6638212262710022617.Spec : Prop :=
  ∀ n, P6638212262710022617.a n = A130129 n

/-- Found by the tactic `unfold_references`. -/
theorem P6638212262710022617.correct : P6638212262710022617.Spec := by
  intro n
  simp only [A130129, Nat.add_sub_cancel, A130129.P6638212262710022617.a, A130129.P11653450629785786375.a, A000337, A000337.P10298485350018343423.a, A003261, A003261.P10775905742820185947.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A130129

/-! ## A130129.P4732159826257394825

`A271771(n+1)+A069229(n)`
-/

namespace A130129.P4732159826257394825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271771 (n + 1) + A069229 n

end

end A130129.P4732159826257394825

namespace A130129

/-- `A271771(n+1)+A069229(n)` -/
def P4732159826257394825.Spec : Prop :=
  ∀ n, P4732159826257394825.a n = A130129 n

/-- Found by the tactic `unfold_references`. -/
theorem P4732159826257394825.correct : P4732159826257394825.Spec := by
  intro n
  simp only [A130129, Nat.add_sub_cancel, A130129.P4732159826257394825.a, A130129.P11653450629785786375.a, A069229, A069229.P9777305323734948243.a, A271771, A271771.P1012351759369634342.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A130129

/-! ## A130129.P6734943565562366635

`A328890(n+1)+A036799(n)`
-/

namespace A130129.P6734943565562366635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328890 (n + 1) + A036799 n

end

end A130129.P6734943565562366635

namespace A130129

/-- `A328890(n+1)+A036799(n)` -/
def P6734943565562366635.Spec : Prop :=
  ∀ n, P6734943565562366635.a n = A130129 n

/-- Found by the tactic `unfold_references`. -/
theorem P6734943565562366635.correct : P6734943565562366635.Spec := by
  intro n
  simp only [A130129, Nat.add_sub_cancel, A130129.P6734943565562366635.a, A130129.P11653450629785786375.a, A036799, A036799.P11890976520549442909.a, A328890, A328890.P10807691076493716178.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A130129

/-!
# A130130: a(0)=0, a(1)=1, a(n)=2 for n >= 2.

The programs for A130130, the canonical program `A130130.P1038976029050826520` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130130 has offset 0).

The definition of A130130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130130.P1038976029050826520

`min(n, 2)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130130

/-- `min(n, 2)` -/
def P1038976029050826520.Spec : Prop :=
  ∀ n, (P1038976029050826520.a n : ℤ) = A130130 n

theorem P1038976029050826520.correct : P1038976029050826520.Spec := by
  intro n
  simp only [A130130]

end A130130

/-!
# A130131: Number of n-lobsters.

The programs for A130131, there is no canonical definition to state claims against.
-/

/-! ## A130131.P6896889922797052318

`A000055(n+1)-A130132(n+1)`
-/

namespace A130131.P6896889922797052318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000055 (n + 1) - A130132 (n + 1)

end

end A130131.P6896889922797052318

/-! ## A130131.P8676297743330832746

`A136605(∑[n+1])-A130132(n+1)`
-/

namespace A130131.P8676297743330832746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136605 (∑ j ∈ Finset.range (n + 1), f1 j) - A130132 (n + 1)

end

end A130131.P8676297743330832746

/-! ## A130131.P14758258341736819483

`A095133(A000124(n))-A130132(n+1)`
-/

namespace A130131.P14758258341736819483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095133 (A000124 n).toNat - A130132 (n + 1)

end

end A130131.P14758258341736819483

/-! ## A130131.P9137087828129885139

`A105821(A133263(n+1))-A130132(n+1)`
-/

namespace A130131.P9137087828129885139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105821 (A133263 (n + 1)).toNat - A130132 (n + 1)

end

end A130131.P9137087828129885139

/-! ## A130131.P761238397269191931

`sqrt(A001256(n+1))-A130132(n+1)`
-/

namespace A130131.P761238397269191931
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001256 (n + 1) : ℝ) - (A130132 (n + 1) : ℝ)

end

end A130131.P761238397269191931

/-!
# A130132: Number of trees on n vertices which are not lobsters.

The programs for A130132, there is no canonical definition to state claims against.
-/

/-! ## A130132.P6124182670662643522

`A000055(n+1)-A130131(n+1)`
-/

namespace A130132.P6124182670662643522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000055 (n + 1) - A130131 (n + 1)

end

end A130132.P6124182670662643522

/-! ## A130132.P15193571416002335837

`A095133(∑[n]+1)-A130131(n+1)`
-/

namespace A130132.P15193571416002335837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095133 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - A130131 (n + 1)

end

end A130132.P15193571416002335837

/-! ## A130132.P9813508802055129705

`A136605(∑[1+n])-A130131(n+1)`
-/

namespace A130132.P9813508802055129705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136605 (∑ j ∈ Finset.range (n + 1), f1 j) - A130131 (n + 1)

end

end A130132.P9813508802055129705

/-! ## A130132.P767073242515467824

`A105821(A133263(n+1))-A130131(n+1)`
-/

namespace A130132.P767073242515467824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105821 (A133263 (n + 1)).toNat - A130131 (n + 1)

end

end A130132.P767073242515467824

/-! ## A130132.P2667753028600984810

`A325106(A011854(n)+2)`
-/

namespace A130132.P2667753028600984810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325106 (A011854 n + 2).toNat

end

end A130132.P2667753028600984810

/-!
# A130133: Terms in A015922 not divisible by 3.

The programs for A130133, there is no canonical definition to state claims against.
-/

/-! ## A130133.P5345604831979553346

`filter[A015922(n+1), A364250(#)]`
-/

namespace A130133.P5345604831979553346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364250 (f1 j).toNat = 1) n)

end

end A130133.P5345604831979553346

/-! ## A130133.P16305700414219116070

`record[A038502(A033554(n+1))]`
-/

namespace A130133.P16305700414219116070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (A033554 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130133.P16305700414219116070

/-! ## A130133.P12138650755426019992

`record[A091684(A015922(n+1))]`
-/

namespace A130133.P12138650755426019992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091684 (A015922 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130133.P12138650755426019992

/-! ## A130133.P4594620258157598103

`filter[A015922(n+1), A011655(#)]`
-/

namespace A130133.P4594620258157598103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011655 (f1 j).toNat = 1) n)

end

end A130133.P4594620258157598103

/-!
# A130134: Even terms in A015922.

The programs for A130134, there is no canonical definition to state claims against.
-/

/-! ## A130134.P13702912531447924526

`filter[A033554(n+1), A120325(#)]`
-/

namespace A130134.P13702912531447924526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A120325 (f1 j).toNat = 1) n)

end

end A130134.P13702912531447924526

/-! ## A130134.P13632250360691377830

`filter[A130133(n+1), A120325(#)]`
-/

namespace A130134.P13632250360691377830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A120325 (f1 j).toNat = 1) n)

end

end A130134.P13632250360691377830

/-!
# A130137: Number of Fibonacci binary words of length n having no 0110 subword. A Fibonacci binary word is a binary word having no 00 subword.

The programs for A130137, the canonical program `A130137.P4256883416811079212` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130137 has offset 0).

The definition of A130137 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130137.P4256883416811079212

`a(n-1)+a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130137

/-- `a(n-1)+a(n-2)-a(n-3)+a(n-4)` -/
def P4256883416811079212.Spec : Prop :=
  ∀ n, P4256883416811079212.a n = A130137 n

theorem P4256883416811079212.correct : P4256883416811079212.Spec := by
  intro n
  simp only [A130137]

end A130137

/-! ## A130137.P466893835936415092

`ogf((1+x+x^3)/(1-x-x^2+x^3-x^4))`
-/

namespace A130137.P466893835936415092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 1] [1, -1, -1, 1, -1] n

end

end A130137.P466893835936415092

namespace A130137

/-- `ogf((1+x+x^3)/(1-x-x^2+x^3-x^4))` -/
def P466893835936415092.Spec : Prop :=
  ∀ n, P466893835936415092.a n = A130137 n

/-- Found by the tactic `generating_function`. -/
theorem P466893835936415092.correct : P466893835936415092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130137, Nat.add_sub_cancel, A130137.P466893835936415092.a, A130137.P4256883416811079212.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130137

/-! ## A130137.P11545647976412052186

`a(n-5)+2*a(n-2)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=7`
-/

namespace A130137.P11545647976412052186
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 5, 7] fun n a =>
  a (n - 5) + 2 * a (n - 2)

end

end A130137.P11545647976412052186

namespace A130137

/-- `a(n-5)+2*a(n-2)` -/
def P11545647976412052186.Spec : Prop :=
  ∀ n, (P11545647976412052186.a n : ℤ) = A130137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11545647976412052186.correct : P11545647976412052186.Spec := by
  sequence_tactic Tactics.keepers_merged [A130137] [A130137.P11545647976412052186.a, A130137.P4256883416811079212.a] []

end A130137

/-! ## A130137.P1157945268590584288

`a(n-1)-(a(n-3)-a(n-2)-a(n-4))` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5`
-/

namespace A130137.P1157945268590584288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 5] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 2) - a (n - 4))

end

end A130137.P1157945268590584288

namespace A130137

/-- `a(n-1)-(a(n-3)-a(n-2)-a(n-4))` -/
def P1157945268590584288.Spec : Prop :=
  ∀ n, P1157945268590584288.a n = A130137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1157945268590584288.correct : P1157945268590584288.Spec := by
  sequence_tactic Tactics.keepers_merged [A130137] [A130137.P1157945268590584288.a, A130137.P4256883416811079212.a] []

end A130137

/-! ## A130137.P8962824766762161272

`∑[A124280(abs(1-n))]`
-/

namespace A130137.P8962824766762161272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124280 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130137.P8962824766762161272

namespace A130137

/-- `∑[A124280(abs(1-n))]` -/
def P8962824766762161272.Spec : Prop :=
  ∀ n, P8962824766762161272.a n = A130137 n

end A130137

/-! ## A130137.P4706282632156771465

`A124280(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A130137.P4706282632156771465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A124280 (n - 1) + a (n - 1)

end

end A130137.P4706282632156771465

namespace A130137

/-- `A124280(n-1)+a(n-1)` -/
def P4706282632156771465.Spec : Prop :=
  ∀ n, P4706282632156771465.a n = A130137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4706282632156771465.correct : P4706282632156771465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130137] [A130137.P4706282632156771465.a, A130137.P4256883416811079212.a] [A124280, A124280.P18427239913399185368.a]

end A130137

/-! ## A130137.P2858838578578170644

`∑[A124280(n)]+1-A124280(n)`
-/

namespace A130137.P2858838578578170644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124280 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A124280 n)

end

end A130137.P2858838578578170644

namespace A130137

/-- `∑[A124280(n)]+1-A124280(n)` -/
def P2858838578578170644.Spec : Prop :=
  ∀ n, P2858838578578170644.a n = A130137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2858838578578170644.correct : P2858838578578170644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130137] [A130137.P2858838578578170644.f1, A130137.P2858838578578170644.a, A130137.P4256883416811079212.a] [A124280, A124280.P18427239913399185368.a]

end A130137

/-! ## A130137.P4364817788439293296

`A124280(n+3)-A124280(n+1)`
-/

namespace A130137.P4364817788439293296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124280 (n + 3) - A124280 (n + 1)

end

end A130137.P4364817788439293296

namespace A130137

/-- `A124280(n+3)-A124280(n+1)` -/
def P4364817788439293296.Spec : Prop :=
  ∀ n, P4364817788439293296.a n = A130137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4364817788439293296.correct : P4364817788439293296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130137] [A130137.P4364817788439293296.a, A130137.P4256883416811079212.a] [A124280, A124280.P18427239913399185368.a]

end A130137

/-!
# A130139: Let f denote the map that replaces k with the concatenation of its nontrivial divisors, written in increasing order, each divisor being written in base 10 in the normal way. Then a(n) = prime reached when starting at 2n+1 and iterating f.

The programs for A130139, there is no canonical definition to state claims against.
-/

/-! ## A130139.P14039956798016984493

`∏{p}[A248713(2*n+1), #]`
-/

namespace A130139.P14039956798016984493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248713 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A130139.P14039956798016984493

/-! ## A130139.P11757929753412472889

`A006530(A248713(Δ[n²]))`
-/

namespace A130139.P11757929753412472889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A248713 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A130139.P11757929753412472889

/-! ## A130139.P30316164172343676

`A085307(A248713(2*n+1))`
-/

namespace A130139.P30316164172343676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085307 (A248713 (2 * n + 1)).toNat

end

end A130139.P30316164172343676

/-! ## A130139.P4402158826150432478

`A014963(or(1, A248713(2*n+1)))`
-/

namespace A130139.P4402158826150432478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (Int.lor 1 (A248713 (2 * n + 1))).toNat

end

end A130139.P4402158826150432478

/-!
# A130141: Let f denote the map that replaces k with the concatenation of its nontrivial divisors, written in decreasing order, each divisor being written in base 10 in the normal way. Then a(n) = prime reached when starting at 2n+1 and iterating f.

The programs for A130141, there is no canonical definition to state claims against.
-/

/-! ## A130141.P12009652754910983230

`A361580(A361580(2*n+1))`
-/

namespace A130141.P12009652754910983230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361580 (A361580 (2 * n + 1)).toNat

end

end A130141.P12009652754910983230

/-! ## A130141.P14199468354562256641

`A130142(n)%A128396(n+4)`
-/

namespace A130141.P14199468354562256641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130142 n) (A128396 (n + 4))

end

end A130141.P14199468354562256641

/-! ## A130141.P10664702502496167508

`A006530(A085307(2*n+1)*A331568(n+4))`
-/

namespace A130141.P10664702502496167508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A085307 (2 * n + 1) * A331568 (n + 4)).toNat

end

end A130141.P10664702502496167508

/-! ## A130141.P10281497945303275745

`A085307(A052126((2*n+1)²)²)`
-/

namespace A130141.P10281497945303275745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085307 (A052126 ((2 * n + 1) ^ 2) ^ 2).toNat

end

end A130141.P10281497945303275745

/-!
# A130145: Number of nonisomorphic orthogonal arrays OA(8*n+4,4,2,2).

The programs for A130145, the canonical program `A130145.P14923829588217701246` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130145 has offset 1).

The definition of A130145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130145.P10058294446617480762

`ogf(1/(1-3x+2x^2+3x^4-3x^5-3x^6+3x^7+2x^9-3x^10+x^11))`
-/

namespace A130145.P10058294446617480762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 2, 0, 3, -3, -3, 3, 0, 2, -3, 1] n

end

end A130145.P10058294446617480762

namespace A130145

/-- `ogf(1/(1-3x+2x^2+3x^4-3x^5-3x^6+3x^7+2x^9-3x^10+x^11))` -/
def P10058294446617480762.Spec : Prop :=
  ∀ n, P10058294446617480762.a n = A130145 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10058294446617480762.correct : P10058294446617480762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130145, Nat.add_sub_cancel, A130145.P10058294446617480762.a, A130145.P14923829588217701246.f1, A130145.P14923829588217701246.a, A115266, A115266.P11944870568603553215.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, -3, 2, 0, 3, -3, -3, 3, 0, 2, -3, 1] [1] [1, -3, 2, 0, 3, -3, -3, 3, 0, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, show m + 11 - 6 = m + 5 by omega, show m + 5 < m + 11 by omega, show m + 11 - 9 = m + 2 by omega, show m + 2 < m + 11 by omega, show m + 11 - 10 = m + 1 by omega, show m + 1 < m + 11 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A130145

/-! ## A130145.P14923829588217701246

`∑[A115266(n)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130145

/-- `∑[A115266(n)]` -/
def P14923829588217701246.Spec : Prop :=
  ∀ n, P14923829588217701246.a n = A130145 (n + 1)

theorem P14923829588217701246.correct : P14923829588217701246.Spec := by
  intro n
  simp only [A130145, Nat.add_sub_cancel]

end A130145

/-! ## A130145.P13039129750302791876

`∑[∑[A028289(n)]]`
-/

namespace A130145.P13039129750302791876
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028289 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130145.P13039129750302791876

namespace A130145

/-- `∑[∑[A028289(n)]]` -/
def P13039129750302791876.Spec : Prop :=
  ∀ n, P13039129750302791876.a n = A130145 (n + 1)

end A130145

/-! ## A130145.P2327070105930548790

`A011779(n)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130145.P2327070105930548790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A011779 n + a (n - 2)

end

end A130145.P2327070105930548790

namespace A130145

/-- `A011779(n)+a(n-2)` -/
def P2327070105930548790.Spec : Prop :=
  ∀ n, P2327070105930548790.a n = A130145 (n + 1)

end A130145

/-! ## A130145.P10555458624306465689

`A057524(n)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A130145.P10555458624306465689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  A057524 n + a (n - 3)

end

end A130145.P10555458624306465689

namespace A130145

/-- `A057524(n)+a(n-3)` -/
def P10555458624306465689.Spec : Prop :=
  ∀ n, P10555458624306465689.a n = A130145 (n + 1)

end A130145

/-! ## A130145.P6606690798677129993

`∑[∑[A307872(n+3)]]`
-/

namespace A130145.P6606690798677129993
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307872 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130145.P6606690798677129993

namespace A130145

/-- `∑[∑[A307872(n+3)]]` -/
def P6606690798677129993.Spec : Prop :=
  ∀ n, P6606690798677129993.a n = A130145 (n + 1)

end A130145

/-! ## A130145.P13674839658759603851

`∑[∑[A029136(2*n)]]`
-/

namespace A130145.P13674839658759603851
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029136 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130145.P13674839658759603851

namespace A130145

/-- `∑[∑[A029136(2*n)]]` -/
def P13674839658759603851.Spec : Prop :=
  ∀ n, P13674839658759603851.a n = A130145 (n + 1)

end A130145

/-! ## A130145.P9323051613642725332

`∑[∑[A029046(2*n)]]`
-/

namespace A130145.P9323051613642725332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029046 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130145.P9323051613642725332

namespace A130145

/-- `∑[∑[A029046(2*n)]]` -/
def P9323051613642725332.Spec : Prop :=
  ∀ n, P9323051613642725332.a n = A130145 (n + 1)

end A130145

/-! ## A130145.P4182823476297960610

`∑[∑[A029265(4*n)]]`
-/

namespace A130145.P4182823476297960610
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029265 (4 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130145.P4182823476297960610

namespace A130145

/-- `∑[∑[A029265(4*n)]]` -/
def P4182823476297960610.Spec : Prop :=
  ∀ n, P4182823476297960610.a n = A130145 (n + 1)

end A130145

/-!
# A130146: n appears k times, where k = last digit of n.

The programs for A130146, the canonical program `A130146.P2136020704062588023` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130146 has offset 1).

The definition of A130146 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130146.P2136020704062588023

`fp[∑[n%10]]`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130146

/-- `fp[∑[n%10]]` -/
def P2136020704062588023.Spec : Prop :=
  ∀ n, (P2136020704062588023.a n : ℤ) = A130146 (n + 1)

theorem P2136020704062588023.correct : P2136020704062588023.Spec := by
  intro n
  simp only [A130146, Nat.add_sub_cancel]

end A130146

/-! ## A130146.P6160959257367295784

`abs(comp[∑[(n-1)%11]]-n)`
-/

namespace A130146.P6160959257367295784
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) 11

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)|

end

end A130146.P6160959257367295784

namespace A130146

/-- `abs(comp[∑[(n-1)%11]]-n)` -/
def P6160959257367295784.Spec : Prop :=
  ∀ n, P6160959257367295784.a n = A130146 (n + 1)

end A130146

/-! ## A130146.P5872081804387296498

`comp[∑[1-(2-n)%10]]-n`
-/

namespace A130146.P5872081804387296498
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (2 - (n : ℤ)) 10

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A130146.P5872081804387296498

namespace A130146

/-- `comp[∑[1-(2-n)%10]]-n` -/
def P5872081804387296498.Spec : Prop :=
  ∀ n, P5872081804387296498.a n = A130146 (n + 1)

end A130146

/-! ## A130146.P9654298695077442412

`fp[A130488(n)]`
-/

namespace A130146.P9654298695077442412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130488 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A130146.P9654298695077442412

namespace A130146

/-- `fp[A130488(n)]` -/
def P9654298695077442412.Spec : Prop :=
  ∀ n, (P9654298695077442412.a n : ℤ) = A130146 (n + 1)

end A130146

/-! ## A130146.P14246847323564495800

`fp[∑[A010879(n)]]`
-/

namespace A130146.P14246847323564495800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A130146.P14246847323564495800

namespace A130146

/-- `fp[∑[A010879(n)]]` -/
def P14246847323564495800.Spec : Prop :=
  ∀ n, (P14246847323564495800.a n : ℤ) = A130146 (n + 1)

end A130146

/-! ## A130146.P12724490103995702091

`comp[A130489(n)]-(n+1)`
-/

namespace A130146.P12724490103995702091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130489 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n + 1 : ℤ)

end

end A130146.P12724490103995702091

namespace A130146

/-- `comp[A130489(n)]-(n+1)` -/
def P12724490103995702091.Spec : Prop :=
  ∀ n, P12724490103995702091.a n = A130146 (n + 1)

end A130146

/-! ## A130146.P9934352780897575447

`comp[∑[A010880(n)]]-(n+1)`
-/

namespace A130146.P9934352780897575447
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010880 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n + 1 : ℤ)

end

end A130146.P9934352780897575447

namespace A130146

/-- `comp[∑[A010880(n)]]-(n+1)` -/
def P9934352780897575447.Spec : Prop :=
  ∀ n, P9934352780897575447.a n = A130146 (n + 1)

end A130146

/-!
# A130147: a(0)=1. a(n+1) = a(floor(n/a(n))) + 1.

The programs for A130147, the canonical program `A130147.P13595082498004345796` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130147 has offset 0).

The definition of A130147 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130147.P13595082498004345796

`1+a(floor((n-1)/a(n-1)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130147

/-- `1+a(floor((n-1)/a(n-1)))` -/
def P13595082498004345796.Spec : Prop :=
  ∀ n, (P13595082498004345796.a n : ℤ) = A130147 n

theorem P13595082498004345796.correct : P13595082498004345796.Spec := by
  intro n
  simp only [A130147]

end A130147

/-! ## A130147.P6822234802799624535

`1+a(ceil(n/a(n-1))-1)` with `a(0)=1`
-/

namespace A130147.P6822234802799624535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (⌈(n : ℚ) / (a (n - 1) : ℚ)⌉ - 1).toNat

end

end A130147.P6822234802799624535

namespace A130147

/-- `1+a(ceil(n/a(n-1))-1)` -/
def P6822234802799624535.Spec : Prop :=
  ∀ n, (P6822234802799624535.a n : ℤ) = A130147 n

end A130147

/-! ## A130147.P13330663184252448191

`19%(18-a(floor((n-1)/a(n-1))))` with `a(0)=1`
-/

namespace A130147.P13330663184252448191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod 19 (18 - a ⌊((n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌋.toNat)

end

end A130147.P13330663184252448191

namespace A130147

/-- `19%(18-a(floor((n-1)/a(n-1))))` -/
def P13330663184252448191.Spec : Prop :=
  ∀ n, P13330663184252448191.a n = A130147 n

end A130147

/-! ## A130147.P13885056683659064611

`a(ceil(n/a(n-1))-1)-log2(1/2)` with `a(0)=1`
-/

namespace A130147.P13885056683659064611
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  a (⌈(n : ℝ) / a (n - 1)⌉ - 1).toNat - Real.logb 2 ((1 : ℚ) / 2 : ℝ)

end

end A130147.P13885056683659064611

namespace A130147

/-- `a(ceil(n/a(n-1))-1)-log2(1/2)` -/
def P13885056683659064611.Spec : Prop :=
  ∀ n, P13885056683659064611.a n = (A130147 n : ℝ)

end A130147

/-! ## A130147.P11375730511314709766

`1+a(A023443(ceil(n/a(n-1))))` with `a(0)=1`
-/

namespace A130147.P11375730511314709766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (A023443 ⌈(n : ℚ) / (a (n - 1) : ℚ)⌉.toNat).toNat

end

end A130147.P11375730511314709766

namespace A130147

/-- `1+a(A023443(ceil(n/a(n-1))))` -/
def P11375730511314709766.Spec : Prop :=
  ∀ n, (P11375730511314709766.a n : ℤ) = A130147 n

end A130147

/-! ## A130147.P711043621139705554

`A261333(a(floor((n-1)/a(n-1))))` with `a(0)=1`
-/

namespace A130147.P711043621139705554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A261333 (a ⌊((n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌋.toNat).toNat

end

end A130147.P711043621139705554

namespace A130147

/-- `A261333(a(floor((n-1)/a(n-1))))` -/
def P711043621139705554.Spec : Prop :=
  ∀ n, P711043621139705554.a n = A130147 n

end A130147

/-! ## A130147.P11267435707823333415

`A358097(a(floor((n-1)/a(n-1))))` with `a(0)=1`
-/

namespace A130147.P11267435707823333415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A358097 (a ⌊((n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌋.toNat).toNat

end

end A130147.P11267435707823333415

namespace A130147

/-- `A358097(a(floor((n-1)/a(n-1))))` -/
def P11267435707823333415.Spec : Prop :=
  ∀ n, P11267435707823333415.a n = A130147 n

end A130147

/-! ## A130147.P6847096131035231089

`A058321(a(floor((n-1)/a(n-1))))-1` with `a(0)=1`
-/

namespace A130147.P6847096131035231089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A058321 (a ⌊((n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌋.toNat).toNat - 1

end

end A130147.P6847096131035231089

namespace A130147

/-- `A058321(a(floor((n-1)/a(n-1))))-1` -/
def P6847096131035231089.Spec : Prop :=
  ∀ n, P6847096131035231089.a n = A130147 n

end A130147

/-!
# A130148: a(1) = a(2) = 1. For n > 1, n is repeated (a(n)+a(n-1)) times.

The programs for A130148, there is no canonical definition to state claims against.
-/

/-! ## A130148.P16508163012512035898

`A107436(lt[A293616(n), n+1])`
-/

namespace A130148.P16508163012512035898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293616 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107436 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130148.P16508163012512035898

/-! ## A130148.P10665105032264961943

`A070939(or(A191925(1+n), A266480(n)))`
-/

namespace A130148.P10665105032264961943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (Int.lor (A191925 (1 + n)) (A266480 n)).toNat

end

end A130148.P10665105032264961943

/-! ## A130148.P10864453219500662001

`floor(sqrt(A137910(n+1)-A000267(n)))`
-/

namespace A130148.P10864453219500662001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A137910 (n + 1) - A000267 n)

end

end A130148.P10864453219500662001

/-! ## A130148.P96589938913068596

`A000523(A370808(n)+A248357(n+1))`
-/

namespace A130148.P96589938913068596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A370808 n + A248357 (n + 1)).toNat

end

end A130148.P96589938913068596

/-! ## A130148.P2027852496138123828

`A000196(A137910(n+1)-A000267(n))`
-/

namespace A130148.P2027852496138123828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A137910 (n + 1) - A000267 n).toNat

end

end A130148.P2027852496138123828

/-! ## A130148.P5087551096650630160

`A003056(floor((n+1)*sqrt(ϕ))%A038123(n+1))`
-/

namespace A130148.P5087551096650630160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.tmod ⌊(n + 1 : ℝ) * Real.sqrt Real.goldenRatio⌋ (A038123 (n + 1))).toNat

end

end A130148.P5087551096650630160

/-! ## A130148.P14019720267394813836

`A130255(A349060(n))`
-/

namespace A130148.P14019720267394813836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130255 (A349060 n).toNat

end

end A130148.P14019720267394813836

/-!
# A130150: Smallest prime with number of digits equal to n-th Fibonacci number.

The programs for A130150, there is no canonical definition to state claims against.
-/

/-! ## A130150.P9504562897748684457

`A003617(∑[a(n-1)-(1-a(n-2))]-n)` with `a(0)=1, a(1)=2`
-/

namespace A130150.P9504562897748684457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003617 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A130150.P9504562897748684457

/-! ## A130150.P14011533020508544848

`A101592(A001595(n+1))`
-/

namespace A130150.P14011533020508544848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101592 (A001595 (n + 1)).toNat

end

end A130150.P14011533020508544848

/-! ## A130150.P982698210529942252

`A139053(A111314(n+1))`
-/

namespace A130150.P982698210529942252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139053 (A111314 (n + 1)).toNat

end

end A130150.P982698210529942252

/-!
# A130151: Period 6: repeat [1, 1, 1, -1, -1, -1].

The programs for A130151, the canonical program `A130151.P4053434824360605867` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130151 has offset 0).

The definition of A130151 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130151.P4053434824360605867

`(-1)^floor(n/3)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130151

/-- `(-1)^floor(n/3)` -/
def P4053434824360605867.Spec : Prop :=
  ∀ n, P4053434824360605867.a n = (A130151 n : ℚ)

end A130151

/-!
# A130153: For each permutation p of {1,2,...,n} define maxabsjump(p) = max(|p(i) - i|, 1<=i<=n); a(n) is the sum of maxabsjumps of all p.

The programs for A130153, there is no canonical definition to state claims against.
-/

/-! ## A130153.P586131323642129865

`record[n%A066060(2*n+5)]`
-/

namespace A130153.P586131323642129865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A066060 (2 * n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130153.P586131323642129865

/-!
# A130154: Triangle read by rows: T(n, k) = 1 + 2*(n-k)*(k-1) (1 <= k <= n).

The programs for A130154, the canonical program `A130154.P10522574722174175207` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130154 has offset 1).

The definition of A130154 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+2*(row(n)-col(n))*col(n)` (program `A130154.P10522574722174175207`, by `A130154.P10522574722174175207.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130154.P10522574722174175207

`1+2*(row(n)-col(n))*col(n)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130154

/-- `1+2*(row(n)-col(n))*col(n)` -/
def P10522574722174175207.Spec : Prop :=
  ∀ n, P10522574722174175207.a n = A130154 (n + 1)

theorem P10522574722174175207.correct : P10522574722174175207.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel]

end A130154

/-! ## A130154.P9760625498170614722

`1+2*(row(n)+1-(col(n)+1))*col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A130154.P9760625498170614722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)) * (SequenceMachineLib.triCol n : ℤ)

end

end A130154.P9760625498170614722

namespace A130154

/-- `1+2*(row(n)+1-(col(n)+1))*col(n)` -/
def P9760625498170614722.Spec : Prop :=
  ∀ n, P9760625498170614722.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9760625498170614722.correct : P9760625498170614722.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P9760625498170614722.a, A130154.P10522574722174175207.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130154

/-! ## A130154.P6556937178654410934

`1+2*(row(n)+1-(col(n)+1))*col(n)*1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A130154.P6556937178654410934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)) * (SequenceMachineLib.triCol n : ℤ) * 1

end

end A130154.P6556937178654410934

namespace A130154

/-- `1+2*(row(n)+1-(col(n)+1))*col(n)*1` -/
def P6556937178654410934.Spec : Prop :=
  ∀ n, P6556937178654410934.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6556937178654410934.correct : P6556937178654410934.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P6556937178654410934.a, A130154.P10522574722174175207.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130154

/-! ## A130154.P8805454557817575722

`1+2*col(n)*(row(n)-col(n))`
-/

namespace A130154.P8805454557817575722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)))

end

end A130154.P8805454557817575722

namespace A130154

/-- `1+2*col(n)*(row(n)-col(n))` -/
def P8805454557817575722.Spec : Prop :=
  ∀ n, P8805454557817575722.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8805454557817575722.correct : P8805454557817575722.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P8805454557817575722.a, A130154.P10522574722174175207.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130154

/-! ## A130154.P839565189527010293

`1-2*(col(n)-row(n))*col(n)`
-/

namespace A130154.P839565189527010293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 2 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)

end

end A130154.P839565189527010293

namespace A130154

/-- `1-2*(col(n)-row(n))*col(n)` -/
def P839565189527010293.Spec : Prop :=
  ∀ n, P839565189527010293.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P839565189527010293.correct : P839565189527010293.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P839565189527010293.a, A130154.P10522574722174175207.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A130154

/-! ## A130154.P6223577793120190619

`or(1, A157528(n))`
-/

namespace A130154.P6223577793120190619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A157528 n)

end

end A130154.P6223577793120190619

namespace A130154

/-- `or(1, A157528(n))` -/
def P6223577793120190619.Spec : Prop :=
  ∀ n, P6223577793120190619.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P118153227519612574

`ceil(A287326(n)/3)`
-/

namespace A130154.P118153227519612574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A287326 n : ℚ) / 3⌉

end

end A130154.P118153227519612574

namespace A130154

/-- `ceil(A287326(n)/3)` -/
def P118153227519612574.Spec : Prop :=
  ∀ n, P118153227519612574.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P3699466404011928819

`2*A004247(n)+1`
-/

namespace A130154.P3699466404011928819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004247 n + 1

end

end A130154.P3699466404011928819

namespace A130154

/-- `2*A004247(n)+1` -/
def P3699466404011928819.Spec : Prop :=
  ∀ n, P3699466404011928819.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3699466404011928819.correct : P3699466404011928819.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P3699466404011928819.a, A130154.P10522574722174175207.a, A004247, A004247.P2751605162508615148.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130154

/-! ## A130154.P8050791115602642387

`2*A077028(n)-1`
-/

namespace A130154.P8050791115602642387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A077028 n - 1

end

end A130154.P8050791115602642387

namespace A130154

/-- `2*A077028(n)-1` -/
def P8050791115602642387.Spec : Prop :=
  ∀ n, P8050791115602642387.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8050791115602642387.correct : P8050791115602642387.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P8050791115602642387.a, A130154.P10522574722174175207.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130154

/-! ## A130154.P9779798529141023061

`3-2*A176270(n)`
-/

namespace A130154.P9779798529141023061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - 2 * A176270 n

end

end A130154.P9779798529141023061

namespace A130154

/-- `3-2*A176270(n)` -/
def P9779798529141023061.Spec : Prop :=
  ∀ n, P9779798529141023061.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9779798529141023061.correct : P9779798529141023061.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P9779798529141023061.a, A130154.P10522574722174175207.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130154

/-! ## A130154.P1334797169503822328

`2*A309555(n)-5`
-/

namespace A130154.P1334797169503822328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A309555 n - 5

end

end A130154.P1334797169503822328

namespace A130154

/-- `2*A309555(n)-5` -/
def P1334797169503822328.Spec : Prop :=
  ∀ n, P1334797169503822328.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1334797169503822328.correct : P1334797169503822328.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P1334797169503822328.a, A130154.P10522574722174175207.a, A309555, A309555.P13111641592475178072.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130154

/-! ## A130154.P3001787475165188158

`2*sqrt(A082043(n))-1`
-/

namespace A130154.P3001787475165188158
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A082043 n : ℝ) - 1

end

end A130154.P3001787475165188158

namespace A130154

/-- `2*sqrt(A082043(n))-1` -/
def P3001787475165188158.Spec : Prop :=
  ∀ n, P3001787475165188158.a n = (A130154 (n + 1) : ℝ)

end A130154

/-! ## A130154.P6732637181267743389

`A005408(A004247(n))`
-/

namespace A130154.P6732637181267743389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A004247 n).toNat

end

end A130154.P6732637181267743389

namespace A130154

/-- `A005408(A004247(n))` -/
def P6732637181267743389.Spec : Prop :=
  ∀ n, P6732637181267743389.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P7151829805505504350

`A004273(A077028(n))`
-/

namespace A130154.P7151829805505504350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A077028 n).toNat

end

end A130154.P7151829805505504350

namespace A130154

/-- `A004273(A077028(n))` -/
def P7151829805505504350.Spec : Prop :=
  ∀ n, P7151829805505504350.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P15106761858672541291

`A065190(A157528(n))`
-/

namespace A130154.P15106761858672541291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (A157528 n).toNat

end

end A130154.P15106761858672541291

namespace A130154

/-- `A065190(A157528(n))` -/
def P15106761858672541291.Spec : Prop :=
  ∀ n, P15106761858672541291.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P1317853431531607863

`A060747(A004247(n)+1)`
-/

namespace A130154.P1317853431531607863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 (A004247 n + 1).toNat

end

end A130154.P1317853431531607863

namespace A130154

/-- `A060747(A004247(n)+1)` -/
def P1317853431531607863.Spec : Prop :=
  ∀ n, P1317853431531607863.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P10332067124064702032

`A004442(2*A004247(n))`
-/

namespace A130154.P10332067124064702032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (2 * A004247 n).toNat

end

end A130154.P10332067124064702032

namespace A130154

/-- `A004442(2*A004247(n))` -/
def P10332067124064702032.Spec : Prop :=
  ∀ n, P10332067124064702032.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P11004244838103075137

`A023443(2*A077028(n))`
-/

namespace A130154.P11004244838103075137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (2 * A077028 n).toNat

end

end A130154.P11004244838103075137

namespace A130154

/-- `A023443(2*A077028(n))` -/
def P11004244838103075137.Spec : Prop :=
  ∀ n, P11004244838103075137.a n = A130154 (n + 1)

end A130154

/-! ## A130154.P9716567499936206634

`A077028(n)+A004247(n)`
-/

namespace A130154.P9716567499936206634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + A004247 n

end

end A130154.P9716567499936206634

namespace A130154

/-- `A077028(n)+A004247(n)` -/
def P9716567499936206634.Spec : Prop :=
  ∀ n, P9716567499936206634.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9716567499936206634.correct : P9716567499936206634.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P9716567499936206634.a, A130154.P10522574722174175207.a, A004247, A004247.P2751605162508615148.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130154

/-! ## A130154.P17821736671747691022

`A101447(n)-A051162(n)`
-/

namespace A130154.P17821736671747691022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101447 n - A051162 n

end

end A130154.P17821736671747691022

namespace A130154

/-- `A101447(n)-A051162(n)` -/
def P17821736671747691022.Spec : Prop :=
  ∀ n, P17821736671747691022.a n = A130154 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17821736671747691022.correct : P17821736671747691022.Spec := by
  intro n
  simp only [A130154, Nat.add_sub_cancel, A130154.P17821736671747691022.a, A130154.P10522574722174175207.a, A051162, A051162.P4484969187050632534.a, A101447, A101447.P4489853314784773764.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130154

/-!
# A130156: a(0)=1. a(n) = number of earlier terms of the sequence that divide the n-th Fibonacci number.

The programs for A130156, there is no canonical definition to state claims against.
-/

/-! ## A130156.P2931425955044760978

`A076982(ceil((n+3)*2^(n-2))-∑[n])`
-/

namespace A130156.P2931425955044760978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076982 (⌈(n + 3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌉ - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A130156.P2931425955044760978

/-! ## A130156.P10531534552286412370

`A166497(A152911(n+2))`
-/

namespace A130156.P10531534552286412370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166497 (A152911 (n + 2)).toNat

end

end A130156.P10531534552286412370

/-! ## A130156.P5451241313897514016

`A217921(A323729(n+2))`
-/

namespace A130156.P5451241313897514016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217921 (A323729 (n + 2)).toNat

end

end A130156.P5451241313897514016

/-! ## A130156.P16754198866137281443

`A054988((n+1)*A271665(2*(n+1)))`
-/

namespace A130156.P16754198866137281443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054988 ((n + 1 : ℤ) * A271665 (2 * (n + 1))).toNat

end

end A130156.P16754198866137281443

/-! ## A130156.P6699817219384257276

`A292262(A292290(n))+A054992(n+1)`
-/

namespace A130156.P6699817219384257276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292262 (A292290 n).toNat + A054992 (n + 1)

end

end A130156.P6699817219384257276

/-!
# A130157: a(1)=1. a(n) = number of earlier terms of {a(k)} that are coprime to A130158(n-1).

The programs for A130157, there is no canonical definition to state claims against.
-/

/-! ## A130157.P13442520157818259352

`A130158(eq[1, A130158(n+2)]+1)`
-/

namespace A130157.P13442520157818259352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130158 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130158 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A130157.P13442520157818259352

/-!
# A130158: Table read by rows in which row n lists the positive divisors of A130157(n).

The programs for A130158, there is no canonical definition to state claims against.
-/

/-! ## A130158.P13401519451177966929

`gcd(A002620(n), A028338(A187829(n+1)))`
-/

namespace A130158.P13401519451177966929
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002620 n) (A028338 (A187829 (n + 1)).toNat)

end

end A130158.P13401519451177966929

/-! ## A130158.P5809620798776683393

`A010783(A082827(n+1))`
-/

namespace A130158.P5809620798776683393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010783 (A082827 (n + 1)).toNat

end

end A130158.P5809620798776683393

/-! ## A130158.P16241508046251971674

`gcd(floor((n/2)²), A060162(A077168(n)))`
-/

namespace A130158.P16241508046251971674
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊((n : ℚ) / 2) ^ 2⌋ (A060162 (A077168 n).toNat)

end

end A130158.P16241508046251971674

/-! ## A130158.P4791858191505854268

`gcd(A002620(n), A028338(A077168(n)))`
-/

namespace A130158.P4791858191505854268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002620 n) (A028338 (A077168 n).toNat)

end

end A130158.P4791858191505854268

/-! ## A130158.P18259532289561988890

`A154402(A264365(n+1)-A210982(n))`
-/

namespace A130158.P18259532289561988890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154402 (A264365 (n + 1) - A210982 n).toNat

end

end A130158.P18259532289561988890

/-!
# A130159: A054525 * A000069.

The programs for A130159, the canonical program `A130159.P6657811149609093730` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130159 has offset 1).

The definition of A130159 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130159.P6657811149609093730

`∑{d}[n+1, A000069(#)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A130159

/-- `∑{d}[n+1, A000069(#)*A008683((n+1)/#)]` -/
def P6657811149609093730.Spec : Prop :=
  ∀ n, P6657811149609093730.a n = A130159 (n + 1)

theorem P6657811149609093730.correct : P6657811149609093730.Spec := by
  intro n
  simp only [A130159, Nat.add_sub_cancel]

end A130159

/-! ## A130159.P15333650530558980594

`A004277(A000010(n+1))-A029881(n+1)`
-/

namespace A130159.P15333650530558980594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A000010 (n + 1)).toNat - A029881 (n + 1)

end

end A130159.P15333650530558980594

namespace A130159

/-- `A004277(A000010(n+1))-A029881(n+1)` -/
def P15333650530558980594.Spec : Prop :=
  ∀ n, P15333650530558980594.a n = A130159 (n + 1)

end A130159

/-! ## A130159.P14761019303160928078

`A130160(∑[1+n])`
-/

namespace A130159.P14761019303160928078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130160 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130159.P14761019303160928078

namespace A130159

/-- `A130160(∑[1+n])` -/
def P14761019303160928078.Spec : Prop :=
  ∀ n, P14761019303160928078.a n = A130159 (n + 1)

end A130159

/-!
# A130160: A051731 * A130159 as a diagonalized matrix.

The programs for A130160, the canonical program `A130160.P15806770847118490500` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130160 has offset 1).

The definition of A130160 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130160.P15806770847118490500

`A051731(n+1)*A130159(A002260(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A130160

/-- `A051731(n+1)*A130159(A002260(n+1))` -/
def P15806770847118490500.Spec : Prop :=
  ∀ n, P15806770847118490500.a n = A130160 (n + 1)

theorem P15806770847118490500.correct : P15806770847118490500.Spec := by
  intro n
  simp only [A130160, Nat.add_sub_cancel]

end A130160

/-! ## A130160.P5827939661168888835

`A051731(n+1)*A130159(A050873(n+1))`
-/

namespace A130160.P5827939661168888835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A130159 (A050873 (n + 1)).toNat

end

end A130160.P5827939661168888835

namespace A130160

/-- `A051731(n+1)*A130159(A050873(n+1))` -/
def P5827939661168888835.Spec : Prop :=
  ∀ n, P5827939661168888835.a n = A130160 (n + 1)

end A130160

/-! ## A130160.P8775657477422307426

`A051731(1+n)*A130159(A134868(n+1))`
-/

namespace A130160.P8775657477422307426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (1 + n) * A130159 (A134868 (n + 1)).toNat

end

end A130160.P8775657477422307426

namespace A130160

/-- `A051731(1+n)*A130159(A134868(n+1))` -/
def P8775657477422307426.Spec : Prop :=
  ∀ n, P8775657477422307426.a n = A130160 (n + 1)

end A130160

/-! ## A130160.P4111222631224770317

`A051731(n+1)*A130159(A307662(n+1))`
-/

namespace A130160.P4111222631224770317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A130159 (A307662 (n + 1)).toNat

end

end A130160.P4111222631224770317

namespace A130160

/-- `A051731(n+1)*A130159(A307662(n+1))` -/
def P4111222631224770317.Spec : Prop :=
  ∀ n, P4111222631224770317.a n = A130160 (n + 1)

end A130160

/-! ## A130160.P1785581220018513661

`A051731(n+1)*A130159(A057555(Δ[n²]))`
-/

namespace A130160.P1785581220018513661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A130159 (A057555 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A130160.P1785581220018513661

namespace A130160

/-- `A051731(n+1)*A130159(A057555(Δ[n²]))` -/
def P1785581220018513661.Spec : Prop :=
  ∀ n, P1785581220018513661.a n = A130160 (n + 1)

end A130160

/-!
# A130161: A054525 * A036989 as a diagonalized matrix.

The programs for A130161, there is no canonical definition to state claims against.
-/

/-! ## A130161.P7213927791377389487

`A036989(A002262(n))*A054525(n+1)`
-/

namespace A130161.P7213927791377389487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036989 (A002262 n).toNat * A054525 (n + 1)

end

end A130161.P7213927791377389487

/-! ## A130161.P5400070234653167208

`A125093(n+1)/A049840(n+1)*A328318(A132442(n+1))`
-/

namespace A130161.P5400070234653167208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125093 (n + 1) : ℚ) / (A049840 (n + 1) : ℚ) * (A328318 (A132442 (n + 1)).toNat : ℚ)

end

end A130161.P5400070234653167208

/-! ## A130161.P1177587366917657874

`A054525(n+1)*A126387(A036561(n))`
-/

namespace A130161.P1177587366917657874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054525 (n + 1) * A126387 (A036561 n).toNat

end

end A130161.P1177587366917657874

/-! ## A130161.P14127145105247614240

`A126387(A036561(n))*A271102(A085383(n+1))`
-/

namespace A130161.P14127145105247614240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126387 (A036561 n).toNat * A271102 (A085383 (n + 1)).toNat

end

end A130161.P14127145105247614240

/-! ## A130161.P14003452196144439587

`A054525(n+1)*A316978(A083140(n+2))`
-/

namespace A130161.P14003452196144439587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054525 (n + 1) * A316978 (A083140 (n + 2)).toNat

end

end A130161.P14003452196144439587

/-!
# A130162: Triangle read by rows: A051731 * A000837 as a diagonalized matrix.

The programs for A130162, there is no canonical definition to state claims against.
-/

/-! ## A130162.P2205056355237120286

`∑{d}[A127093(n+1), A100953(#)]`
-/

namespace A130162.P2205056355237120286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A100953 d

end

end A130162.P2205056355237120286

/-! ## A130162.P14730721828368932440

`∑{d}[A176079(n+1)+1, A100953(#)]`
-/

namespace A130162.P14730721828368932440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176079 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A100953 d

end

end A130162.P14730721828368932440

/-! ## A130162.P13549530520524189683

`A000837(A002260(1+n))*A051731(n+1)`
-/

namespace A130162.P13549530520524189683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (A002260 (1 + n)).toNat * A051731 (n + 1)

end

end A130162.P13549530520524189683

/-! ## A130162.P5136826658454233001

`A000837(A002262(n)+1)*A051731(n+1)`
-/

namespace A130162.P5136826658454233001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (A002262 n + 1).toNat * A051731 (n + 1)

end

end A130162.P5136826658454233001

/-! ## A130162.P7545432392777915284

`A000837(A050873(n+1))*A051731(n+1)`
-/

namespace A130162.P7545432392777915284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (A050873 (n + 1)).toNat * A051731 (n + 1)

end

end A130162.P7545432392777915284

/-! ## A130162.P9272994889058523430

`A000837(A123275(n+1))*A051731(n+1)`
-/

namespace A130162.P9272994889058523430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (A123275 (n + 1)).toNat * A051731 (n + 1)

end

end A130162.P9272994889058523430

/-! ## A130162.P14426570973662994415

`A000837(A127093(n+1))*A051731(n+1)`
-/

namespace A130162.P14426570973662994415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (A127093 (n + 1)).toNat * A051731 (n + 1)

end

end A130162.P14426570973662994415

/-! ## A130162.P4132348679739809648

`A182720(n+1)-A018783(A307662(n+1))`
-/

namespace A130162.P4132348679739809648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182720 (n + 1) - A018783 (A307662 (n + 1)).toNat

end

end A130162.P4132348679739809648

/-! ## A130162.P10810844928554023287

`A000837(A112544(n+1))*A051731(n+1)`
-/

namespace A130162.P10810844928554023287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (A112544 (n + 1)).toNat * A051731 (n + 1)

end

end A130162.P10810844928554023287

/-! ## A130162.P10044568545184615928

`A168532(A120913(n+1))`
-/

namespace A130162.P10044568545184615928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168532 (A120913 (n + 1)).toNat

end

end A130162.P10044568545184615928

/-!
# A130163: Numbers k such that k^2 divides 2*Fibonacci(k).

The programs for A130163, there is no canonical definition to state claims against.
-/

/-! ## A130163.P339137900337888455

`A231290(a(n-2))-24` with `a(0)=1, a(1)=12, a(2)=24`
-/

namespace A130163.P339137900337888455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12, 24] fun n a =>
  A231290 (a (n - 2)).toNat - 24

end

end A130163.P339137900337888455

/-!
# A130164: Numbers k such that k^2 divides 3*Fibonacci(k).

The programs for A130164, there is no canonical definition to state claims against.
-/

/-! ## A130164.P15712489307155360986

`Δ[A147552(n)]*A160121(A118970(n))`
-/

namespace A130164.P15712489307155360986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A160121 (A118970 n).toNat

end

end A130164.P15712489307155360986

/-!
# A130165: a(1)=1; a(n)=prime(mod(a(n-1),10)).

The programs for A130165, the canonical program `A130165.P14772956894801935283` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130165 has offset 1).

The definition of A130165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-1)%10)` (program `A130165.P14772956894801935283`, by `A130165.P14772956894801935283.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130165.P7420603667845929326

`ogf((1+2x+3x^2+5x^3+10x^4)/(1-x^4))`
-/

namespace A130165.P7420603667845929326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 5, 10] [1, 0, 0, 0, -1] n

end

end A130165.P7420603667845929326

namespace A130165

/-- `ogf((1+2x+3x^2+5x^3+10x^4)/(1-x^4))` -/
def P7420603667845929326.Spec : Prop :=
  ∀ n, P7420603667845929326.a n = A130165 (n + 1)

end A130165

/-! ## A130165.P14772956894801935283

`A000040(a(n-1)%10)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130165

/-- `A000040(a(n-1)%10)` -/
def P14772956894801935283.Spec : Prop :=
  ∀ n, P14772956894801935283.a n = A130165 (n + 1)

theorem P14772956894801935283.correct : P14772956894801935283.Spec := by
  intro n
  simp only [A130165, Nat.add_sub_cancel]

end A130165

/-!
# A130166: a(1)=1; a(n)=prime(mod(a(n-1),1000)).

The programs for A130166, the canonical program `A130166.P259495630228623064` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130166 has offset 1).

The definition of A130166 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-1)%1000)` (program `A130166.P259495630228623064`, by `A130166.P259495630228623064.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130166.P259495630228623064

`A000040(a(n-1)%1000)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130166

/-- `A000040(a(n-1)%1000)` -/
def P259495630228623064.Spec : Prop :=
  ∀ n, P259495630228623064.a n = A130166 (n + 1)

theorem P259495630228623064.correct : P259495630228623064.Spec := by
  intro n
  simp only [A130166, Nat.add_sub_cancel]

end A130166

/-!
# A130167: Another version of triangle in A127743.

The programs for A130167, there is no canonical definition to state claims against.
-/

/-! ## A130167.P2985547567443341536

`A269396(A084938(n)+1)-1`
-/

namespace A130167.P2985547567443341536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269396 (A084938 n + 1).toNat - 1

end

end A130167.P2985547567443341536

/-! ## A130167.P18137940106685476838

`A084938(n)-A010893(A069777(n))`
-/

namespace A130167.P18137940106685476838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n - A010893 ((A069777 n).toNat + 13)

end

end A130167.P18137940106685476838

/-! ## A130167.P4704691655650360588

`A084938(n)-A010893(A091351(n))`
-/

namespace A130167.P4704691655650360588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n - A010893 ((A091351 n).toNat + 13)

end

end A130167.P4704691655650360588

/-! ## A130167.P16889780170450049477

`A084938(n)-A010893(A125781(n))`
-/

namespace A130167.P16889780170450049477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n - A010893 ((A125781 n).toNat + 13)

end

end A130167.P16889780170450049477

/-! ## A130167.P5147844552786605275

`A084938(n)-A010893(A213275(n))`
-/

namespace A130167.P5147844552786605275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n - A010893 ((A213275 n).toNat + 13)

end

end A130167.P5147844552786605275

/-!
# A130168: a(n) = (b(n) + b(n+1))/3, where b(n) = A000366(n).

The programs for A130168, there is no canonical definition to state claims against.
-/

/-! ## A130168.P11799869538847412619

`A130169(n+1)+A130169(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A130168.P11799869538847412619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130169 (n + 1) + A130169 (n + 1) - a (n - 1)

end

end A130168.P11799869538847412619

/-! ## A130168.P721494045458634999

`A343198(∑[n+1])`
-/

namespace A130168.P721494045458634999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343198 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130168.P721494045458634999

/-! ## A130168.P3339558907782991921

`record[A343198(∑[char[∑[n]]]²-n)]`
-/

namespace A130168.P3339558907782991921
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343198 ((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130168.P3339558907782991921

/-!
# A130169: a(1) = 1; for n>1, a(n) = (c(n) + c(n+1))/2, where c(n) = A130168(n).

The programs for A130169, there is no canonical definition to state claims against.
-/

/-! ## A130169.P12865365631732993672

`A343198(record[a(n-1)+n])` with `a(0)=1, a(1)=0`
-/

namespace A130169.P12865365631732993672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343198 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A130169.P12865365631732993672

/-!
# A130170: "Stapled" intervals are defined in A090318. Call a stapled interval "maximal" if it is not a proper subinterval of any other stapled interval. Sequence gives starting points of maximal stapled intervals.

The programs for A130170, there is no canonical definition to state claims against.
-/

/-! ## A130170.P10796583734104304133

`and(A130171(n+1), A260196(A001006(n)))`
-/

namespace A130170.P10796583734104304133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130171 (n + 1)) (A260196 (A001006 n).toNat)

end

end A130170.P10796583734104304133

/-! ## A130170.P15842046300637282059

`and(A130171(n+1), A260196(A194563(n+1)))`
-/

namespace A130170.P15842046300637282059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130171 (n + 1)) (A260196 (A194563 (n + 1)).toNat)

end

end A130170.P15842046300637282059

/-! ## A130170.P11764178512861717116

`A130171(n+1)-A002448(A051440(n))`
-/

namespace A130170.P11764178512861717116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130171 (n + 1) - A002448 (A051440 n).toNat

end

end A130170.P11764178512861717116

/-! ## A130170.P6275213390152831065

`A130171(n+1)-A295976(A003462(n))`
-/

namespace A130170.P6275213390152831065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130171 (n + 1) - A295976 (A003462 n).toNat

end

end A130170.P6275213390152831065

/-! ## A130170.P8711191990007734384

`A130171(n+1)-A049084(A026532(n+1))`
-/

namespace A130170.P8711191990007734384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130171 (n + 1) - A049084 (A026532 (n + 1)).toNat

end

end A130170.P8711191990007734384

/-!
# A130171: "Stapled" intervals are defined in A090318. Call a stapled interval "minimal" if it does not contain any proper stapled subinterval. Sequence gives starting points of minimal stapled intervals.

The programs for A130171, there is no canonical definition to state claims against.
-/

/-! ## A130171.P17965541486799747841

`A130170(n+1)+A002448(A051440(n))`
-/

namespace A130171.P17965541486799747841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130170 (n + 1) + A002448 (A051440 n).toNat

end

end A130171.P17965541486799747841

/-! ## A130171.P15071619065540218283

`A151930(A005183(n))+A130170(n+1)`
-/

namespace A130171.P15071619065540218283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151930 (A005183 n).toNat + A130170 (n + 1)

end

end A130171.P15071619065540218283

/-! ## A130171.P3933152788465820056

`A130170(n+1)+A130123(A106515(n))`
-/

namespace A130171.P3933152788465820056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130170 (n + 1) + A130123 (A106515 n).toNat

end

end A130171.P3933152788465820056

/-! ## A130171.P7240371813602306873

`A295976(A003462(n))+A130170(n+1)`
-/

namespace A130171.P7240371813602306873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295976 (A003462 n).toNat + A130170 (n + 1)

end

end A130171.P7240371813602306873

/-! ## A130171.P7055492596469247881

`A130170(n+1)+A049084(A026532(n+1))`
-/

namespace A130171.P7055492596469247881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130170 (n + 1) + A049084 (A026532 (n + 1)).toNat

end

end A130171.P7055492596469247881

/-!
# A130172: Let f(i) = prime( f(i - 1) (modulo 10^n) ) with f(0) = 1; a(n) is the term where the period of the sequence f(i) begins to repeat.

The programs for A130172, there is no canonical definition to state claims against.
-/

/-! ## A130172.P17741507604809710917

`A361523(A277551(n+1))+1`
-/

namespace A130172.P17741507604809710917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361523 (A277551 (n + 1)).toNat + 1

end

end A130172.P17741507604809710917

/-!
# A130174: a(n) = n-1 + (total number of digits in a(1), ..., a(n-1)).

The programs for A130174, the canonical program `A130174.P12281293716126292394` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130174 has offset 1).

The definition of A130174 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130174.P12281293716126292394

`a(n-1)+1+A055642(a(n-1))` with `a(0)=0`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A130174

/-- `a(n-1)+1+A055642(a(n-1))` -/
def P12281293716126292394.Spec : Prop :=
  ∀ n, P12281293716126292394.a n = A130174 (n + 1)

theorem P12281293716126292394.correct : P12281293716126292394.Spec := by
  intro n
  simp only [A130174, Nat.add_sub_cancel]

end A130174

/-! ## A130174.P11138951677622972463

`A337843(1+a(n-1))` with `a(0)=0`
-/

namespace A130174.P11138951677622972463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A337843 (1 + a (n - 1)).toNat

end

end A130174.P11138951677622972463

namespace A130174

/-- `A337843(1+a(n-1))` -/
def P11138951677622972463.Spec : Prop :=
  ∀ n, P11138951677622972463.a n = A130174 (n + 1)

end A130174

/-! ## A130174.P6837554495083975727

`∑[A004218(A065033((6*row(n))²))]`
-/

namespace A130174.P6837554495083975727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 (A065033 ((6 * SequenceMachineLib.triRow n) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130174.P6837554495083975727

namespace A130174

/-- `∑[A004218(A065033((6*row(n))²))]` -/
def P6837554495083975727.Spec : Prop :=
  ∀ n, P6837554495083975727.a n = A130174 (n + 1)

end A130174

/-! ## A130174.P17874385472590107574

`∑[A055642(A055999(n+6)-3)]-2`
-/

namespace A130174.P17874385472590107574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A055999 (n + 6) - 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A130174.P17874385472590107574

namespace A130174

/-- `∑[A055642(A055999(n+6)-3)]-2` -/
def P17874385472590107574.Spec : Prop :=
  ∀ n, P17874385472590107574.a n = A130174 (n + 1)

end A130174

/-! ## A130174.P7760716482559567267

`A318919(1+n)-1`
-/

namespace A130174.P7760716482559567267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318919 (1 + n) - 1

end

end A130174.P7760716482559567267

namespace A130174

/-- `A318919(1+n)-1` -/
def P7760716482559567267.Spec : Prop :=
  ∀ n, P7760716482559567267.a n = A130174 (n + 1)

end A130174

/-! ## A130174.P11032193560834693896

`A023443(A318919(n+1))`
-/

namespace A130174.P11032193560834693896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A318919 (n + 1)).toNat

end

end A130174.P11032193560834693896

namespace A130174

/-- `A023443(A318919(n+1))` -/
def P11032193560834693896.Spec : Prop :=
  ∀ n, P11032193560834693896.a n = A130174 (n + 1)

end A130174

/-!
# A130175: 2n+1 appears (last digit of 2n+1) times .

The programs for A130175, the canonical program `A130175.P16450802471979067473` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130175 has offset 1).

The definition of A130175 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5554 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130175.P16450802471979067473

`filter[A130146(1+n), A000035(#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130175

/-- `filter[A130146(1+n), A000035(#)]` -/
def P16450802471979067473.Spec : Prop :=
  ∀ n, P16450802471979067473.a n = A130175 (n + 1)

theorem P16450802471979067473.correct : P16450802471979067473.Spec := by
  intro n
  simp only [A130175, Nat.add_sub_cancel]

end A130175

/-! ## A130175.P15885628374982511184

`A001650(∑[11^A184946(n)])`
-/

namespace A130175.P15885628374982511184
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 : ℚ) ^ (A184946 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A130175.P15885628374982511184

namespace A130175

/-- `A001650(∑[11^A184946(n)])` -/
def P15885628374982511184.Spec : Prop :=
  ∀ n, P15885628374982511184.a n = A130175 (n + 1)

end A130175

/-!
# A130176: Numbers n with property that the largest prime factor is a Sophie Germain prime.

The programs for A130176, there is no canonical definition to state claims against.
-/

/-! ## A130176.P6213625944191897713

`∪[12*(n+1)-(n+1), A156541(n+2)]`
-/

namespace A130176.P6213625944191897713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * (n + 1) : ℤ) - (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156541 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A130176.P6213625944191897713

/-! ## A130176.P1938386446161954252

`eq[1, A156542(A006530(1+n))]+1`
-/

namespace A130176.P1938386446161954252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (A006530 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A130176.P1938386446161954252

/-! ## A130176.P9674750429718631930

`eq[1, A050412(A006530(2+n))]+2`
-/

namespace A130176.P9674750429718631930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050412 (A006530 (2 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A130176.P9674750429718631930

/-! ## A130176.P5210862794732901262

`lt[2*A006530(n+2), A006530(2*A006530(n+2)+1)]+2`
-/

namespace A130176.P5210862794732901262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006530 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A006530 (n + 2) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A130176.P5210862794732901262

/-! ## A130176.P13631583587036391285

`A156541(2+n%A144378(3*n+4))`
-/

namespace A130176.P13631583587036391285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156541 (2 + Int.tmod (n : ℤ) (A144378 (3 * n + 4))).toNat

end

end A130176.P13631583587036391285

/-!
# A130178: Triangular numbers which are the average of two consecutive primes.

The programs for A130178, there is no canonical definition to state claims against.
-/

/-! ## A130178.P16229708853648209673

`A298077(1+n)/2`
-/

namespace A130178.P16229708853648209673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A298077 (1 + n) : ℚ) / 2

end

end A130178.P16229708853648209673

/-! ## A130178.P10869972076934128903

`C(1+A181902(n+2), 2)`
-/

namespace A130178.P10869972076934128903
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A181902 (n + 2)).toNat 2

end

end A130178.P10869972076934128903

/-! ## A130178.P3468977554677073616

`C(round(sqrt(A298077(n+1)))+1, 2)`
-/

namespace A130178.P3468977554677073616
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (A298077 (n + 1) : ℝ)) + 1).toNat 2

end

end A130178.P3468977554677073616

/-! ## A130178.P11618482865222175332

`A000217(A181902(2+n))`
-/

namespace A130178.P11618482865222175332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A181902 (2 + n)).toNat

end

end A130178.P11618482865222175332

/-! ## A130178.P5277402089638820851

`A161680(A181902(n+2)+1)`
-/

namespace A130178.P5277402089638820851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A181902 (n + 2) + 1).toNat

end

end A130178.P5277402089638820851

/-! ## A130178.P17340217867622431784

`A160791(2*A181902(n+2))`
-/

namespace A130178.P17340217867622431784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160791 (2 * A181902 (n + 2)).toNat

end

end A130178.P17340217867622431784

/-! ## A130178.P1379799043766485692

`∩[A024675(n+1), A000217(n)]`
-/

namespace A130178.P1379799043766485692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130178.P1379799043766485692

/-! ## A130178.P10415292118849028532

`∩[A000217(n), A145025(n+1)]`
-/

namespace A130178.P10415292118849028532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130178.P10415292118849028532

/-! ## A130178.P17869999404546575070

`∩[A024675(n+1), A253145(n)]`
-/

namespace A130178.P17869999404546575070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130178.P17869999404546575070

/-! ## A130178.P11588759102816994950

`∩[A145025(n+1), A253145(n)]`
-/

namespace A130178.P11588759102816994950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130178.P11588759102816994950

/-!
# A130179: Largest k such that k <= 81*(number of digits of k^n)*(number of digits of k^(n+1)).

The programs for A130179, there is no canonical definition to state claims against.
-/

/-! ## A130179.P4402076818274231517

`81*A130085(n+1)`
-/

namespace A130179.P4402076818274231517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  81 * A130085 (n + 1)

end

end A130179.P4402076818274231517

/-! ## A130179.P10843299552927667414

`A097399(A130085(n+1))`
-/

namespace A130179.P10843299552927667414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097399 (A130085 (n + 1)).toNat

end

end A130179.P10843299552927667414

/-!
# A130183: Row sums of triangle A130182.

The programs for A130183, there is no canonical definition to state claims against.
-/

/-! ## A130183.P11038108699545950177

`A079415(n+1)-A079438(A224239(n+1))`
-/

namespace A130183.P11038108699545950177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079415 (n + 1) - A079438 (A224239 (n + 1)).toNat

end

end A130183.P11038108699545950177

/-!
# A130184: Row sums of unsigned triangle A130182.

The programs for A130184, there is no canonical definition to state claims against.
-/

/-! ## A130184.P14931890009373545174

`or(A008619(A132473(n)), A186372(n))`
-/

namespace A130184.P14931890009373545174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008619 (A132473 n).toNat) (A186372 n)

end

end A130184.P14931890009373545174

/-! ## A130184.P4376436967144330142

`or(A008619(A132473(n)), A123260(n+1))`
-/

namespace A130184.P4376436967144330142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008619 (A132473 n).toNat) (A123260 (n + 1))

end

end A130184.P4376436967144330142

/-!
# A130185: Third column (m=2) of triangle A130182.

The programs for A130185, there is no canonical definition to state claims against.
-/

/-! ## A130185.P14184461976748968613

`A129465(n)+(n+2)*n*a(n-1)` with `a(0)=1`
-/

namespace A130185.P14184461976748968613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129465 n + (n + 2 : ℤ) * ((n : ℤ) * a (n - 1))

end

end A130185.P14184461976748968613

/-! ## A130185.P12471954503895459360

`(n+2)*n*a(n-1)+A142070(A000217(n))*A323618(n+4)` with `a(0)=1`
-/

namespace A130185.P12471954503895459360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 2 : ℤ) * ((n : ℤ) * a (n - 1)) + A142070 (A000217 n).toNat * A323618 (n + 4)

end

end A130185.P12471954503895459360

/-! ## A130185.P8783616439544241137

`A130182(∑[n+2]+3)`
-/

namespace A130185.P8783616439544241137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130182 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A130185.P8783616439544241137

/-!
# A130186: Fourth column (m=3) of triangle A130182.

The programs for A130186, there is no canonical definition to state claims against.
-/

/-! ## A130186.P3984775744022873990

`A130182(∑[n+3]+6)`
-/

namespace A130186.P3984775744022873990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130182 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A130186.P3984775744022873990

/-!
# A130187: Numerators of rationals r(n) related to the z-sequence of the Sheffer matrix A060821 for Hermite polynomials.

The programs for A130187, there is no canonical definition to state claims against.
-/

/-! ## A130187.P13113417840985678224

`A001147(n+1)/A000265(n+1)`
-/

namespace A130187.P13113417840985678224
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001147 (n + 1) : ℚ) / (A000265 (n + 1) : ℚ)

end

end A130187.P13113417840985678224

/-! ## A130187.P4908067510714670820

`∏[gcd(2*n, -∏[-n^(n%2)])]*A036069(2*(n+1))`
-/

namespace A130187.P4908067510714670820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ (n % 2) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) (-(∏ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A036069 (2 * (n + 1))

end

end A130187.P4908067510714670820

/-! ## A130187.P15480698397019062159

`ratio[A001790(n)]*A001147(n)`
-/

namespace A130187.P15480698397019062159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A001147 n : ℚ)

end

end A130187.P15480698397019062159

/-! ## A130187.P9729382213144768191

`A001790(1+n)*A049606(n)`
-/

namespace A130187.P9729382213144768191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 (1 + n) * A049606 n

end

end A130187.P9729382213144768191

/-! ## A130187.P9714458590627532913

`A004730(2*n+1)*A049606(n)`
-/

namespace A130187.P9714458590627532913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004730 (2 * n + 1) * A049606 n

end

end A130187.P9714458590627532913

/-! ## A130187.P11280349989087474330

`A004730(2*n+1)*A095987(2*n)`
-/

namespace A130187.P11280349989087474330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004730 (2 * n + 1) * A095987 (2 * n)

end

end A130187.P11280349989087474330

/-! ## A130187.P11301379638164781493

`∏[gcd(n, A046983(n))]*A036069(2*(n+1))`
-/

namespace A130187.P11301379638164781493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A046983 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A036069 (2 * (n + 1))

end

end A130187.P11301379638164781493

/-! ## A130187.P17921018937785128190

`∏[gcd(2*n, A290716(n))]*A036069(2*(n+1))`
-/

namespace A130187.P17921018937785128190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) (A290716 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A036069 (2 * (n + 1))

end

end A130187.P17921018937785128190

/-! ## A130187.P12358014230847206633

`A001790(n+1)/A001790(n)*A001147(n)`
-/

namespace A130187.P12358014230847206633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001790 (n + 1) : ℚ) / (A001790 n : ℚ) * (A001147 n : ℚ)

end

end A130187.P12358014230847206633

/-! ## A130187.P3608246750033080863

`A001790(n+1)/A046161(n)*A000165(n)`
-/

namespace A130187.P3608246750033080863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001790 (n + 1) : ℚ) / (A046161 n : ℚ) * (A000165 n : ℚ)

end

end A130187.P3608246750033080863

/-! ## A130187.P6310459621724255265

`lcm(n+1, ∏[2*n+1])/(n+1)`
-/

namespace A130187.P6310459621724255265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (∏ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A130187.P6310459621724255265

/-!
# A130188: Denominators of rationals r(n) related to the z-sequence of the Sheffer matrix A060821 for Hermite polynomials.

The programs for A130188, the canonical program `A130188.P16611878262643531745` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130188 has offset 0).

The definition of A130188 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130188.P253797921103129161

`2^(val(1+n, 2)+n)`
-/

namespace A130188.P253797921103129161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (SequenceMachineLib.valuation (1 + n) 2 + n)

end

end A130188.P253797921103129161

namespace A130188

/-- `2^(val(1+n, 2)+n)` -/
def P253797921103129161.Spec : Prop :=
  ∀ n, (P253797921103129161.a n : ℤ) = A130188 n

end A130188

/-! ## A130188.P16611878262643531745

`2^n*gcd(2^n, n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130188

/-- `2^n*gcd(2^n, n+1)` -/
def P16611878262643531745.Spec : Prop :=
  ∀ n, (P16611878262643531745.a n : ℤ) = A130188 n

theorem P16611878262643531745.correct : P16611878262643531745.Spec := by
  intro n
  simp only [A130188]

end A130188

/-! ## A130188.P12660689408494115377

`(or(n, n+1)-n)*2^n`
-/

namespace A130188.P12660689408494115377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.lor n (n + 1) : ℤ) - (n : ℤ)) * (2 ^ n : ℤ)

end

end A130188.P12660689408494115377

namespace A130188

/-- `(or(n, n+1)-n)*2^n` -/
def P12660689408494115377.Spec : Prop :=
  ∀ n, P12660689408494115377.a n = A130188 n

end A130188

/-! ## A130188.P3213005392841566226

`2^n*xor(n, or(n, n+1))`
-/

namespace A130188.P3213005392841566226
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.xor n (Nat.lor n (n + 1))

end

end A130188.P3213005392841566226

namespace A130188

/-- `2^n*xor(n, or(n, n+1))` -/
def P3213005392841566226.Spec : Prop :=
  ∀ n, (P3213005392841566226.a n : ℤ) = A130188 n

end A130188

/-! ## A130188.P3113997294388662186

`and(n+1, xor(n, -1))*2^n`
-/

namespace A130188.P3113997294388662186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (Int.xor (n : ℤ) (-1)) * (2 ^ n : ℤ)

end

end A130188.P3113997294388662186

namespace A130188

/-- `and(n+1, xor(n, -1))*2^n` -/
def P3113997294388662186.Spec : Prop :=
  ∀ n, P3113997294388662186.a n = A130188 n

end A130188

/-! ## A130188.P10982273322761146219

`2^n*and(n+1, -(n+1))`
-/

namespace A130188.P10982273322761146219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * Int.land (n + 1 : ℤ) (-(n + 1 : ℤ))

end

end A130188.P10982273322761146219

namespace A130188

/-- `2^n*and(n+1, -(n+1))` -/
def P10982273322761146219.Spec : Prop :=
  ∀ n, P10982273322761146219.a n = A130188 n

end A130188

/-! ## A130188.P6089677785474928394

`2^n*round(xor(n, n+1)/2)`
-/

namespace A130188.P6089677785474928394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * SequenceMachineLib.roundAway ((Nat.xor n (n + 1) : ℚ) / 2)

end

end A130188.P6089677785474928394

namespace A130188

/-- `2^n*round(xor(n, n+1)/2)` -/
def P6089677785474928394.Spec : Prop :=
  ∀ n, P6089677785474928394.a n = A130188 n

end A130188

/-! ## A130188.P16830448736584525417

`2^(log2(xor(n, or(n, n+1)))+n)`
-/

namespace A130188.P16830448736584525417
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.logb 2 (Nat.xor n (Nat.lor n (n + 1)) : ℝ) + (n : ℝ))

end

end A130188.P16830448736584525417

namespace A130188

/-- `2^(log2(xor(n, or(n, n+1)))+n)` -/
def P16830448736584525417.Spec : Prop :=
  ∀ n, P16830448736584525417.a n = (A130188 n : ℝ)

end A130188

/-! ## A130188.P1575752005713241016

`(xor(n+1, n)+1)*2^(n-1)`
-/

namespace A130188.P1575752005713241016
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor (n + 1) n + 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A130188.P1575752005713241016

namespace A130188

/-- `(xor(n+1, n)+1)*2^(n-1)` -/
def P1575752005713241016.Spec : Prop :=
  ∀ n, P1575752005713241016.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P12887576372781586573

`(xor(n, n+1)+1)/2*2^n`
-/

namespace A130188.P12887576372781586573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (n + 1) + 1 : ℚ) / 2 * (2 ^ n : ℚ)

end

end A130188.P12887576372781586573

namespace A130188

/-- `(xor(n, n+1)+1)/2*2^n` -/
def P12887576372781586573.Spec : Prop :=
  ∀ n, P12887576372781586573.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P4122816249994889046

`(1-and(n, n+1)+n)*2^n`
-/

namespace A130188.P4122816249994889046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.land n (n + 1) : ℤ) + (n : ℤ)) * (2 ^ n : ℤ)

end

end A130188.P4122816249994889046

namespace A130188

/-- `(1-and(n, n+1)+n)*2^n` -/
def P4122816249994889046.Spec : Prop :=
  ∀ n, P4122816249994889046.a n = A130188 n

end A130188

/-! ## A130188.P4187283454903636040

`2^(A007814(n+1)+n)`
-/

namespace A130188.P4187283454903636040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A007814 (n + 1) + (n : ℤ) : ℤ)

end

end A130188.P4187283454903636040

namespace A130188

/-- `2^(A007814(n+1)+n)` -/
def P4187283454903636040.Spec : Prop :=
  ∀ n, P4187283454903636040.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P11714464880218588720

`2^n*A006519(n+1)`
-/

namespace A130188.P11714464880218588720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A006519 (n + 1)

end

end A130188.P11714464880218588720

namespace A130188

/-- `2^n*A006519(n+1)` -/
def P11714464880218588720.Spec : Prop :=
  ∀ n, P11714464880218588720.a n = A130188 n

end A130188

/-! ## A130188.P14265936881837694739

`2^(A085058(n)-2+n)`
-/

namespace A130188.P14265936881837694739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A085058 n - 2 + (n : ℤ) : ℤ)

end

end A130188.P14265936881837694739

namespace A130188

/-- `2^(A085058(n)-2+n)` -/
def P14265936881837694739.Spec : Prop :=
  ∀ n, P14265936881837694739.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P245779159859319448

`2^(A001511(n+1)+n-1)`
-/

namespace A130188.P245779159859319448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001511 (n + 1) + ((n : ℤ) - 1) : ℤ)

end

end A130188.P245779159859319448

namespace A130188

/-- `2^(A001511(n+1)+n-1)` -/
def P245779159859319448.Spec : Prop :=
  ∀ n, P245779159859319448.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P15954315443170399260

`2^(n+1-A088705(n+1))`
-/

namespace A130188.P15954315443170399260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n + 1 : ℤ) - A088705 (n + 1) : ℤ)

end

end A130188.P15954315443170399260

namespace A130188

/-- `2^(n+1-A088705(n+1))` -/
def P15954315443170399260.Spec : Prop :=
  ∀ n, P15954315443170399260.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P7115978918625544461

`2^(A089080(n+2)+n-2)`
-/

namespace A130188.P7115978918625544461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A089080 (n + 2) + ((n : ℤ) - 2) : ℤ)

end

end A130188.P7115978918625544461

namespace A130188

/-- `2^(A089080(n+2)+n-2)` -/
def P7115978918625544461.Spec : Prop :=
  ∀ n, P7115978918625544461.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P16694710466216316831

`2^(n-1)*A171977(n+1)`
-/

namespace A130188.P16694710466216316831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A171977 (n + 1) : ℚ)

end

end A130188.P16694710466216316831

namespace A130188

/-- `2^(n-1)*A171977(n+1)` -/
def P16694710466216316831.Spec : Prop :=
  ∀ n, P16694710466216316831.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P2325922981020236205

`2^(n-2)*A059159(n+1)`
-/

namespace A130188.P2325922981020236205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A059159 (n + 1) : ℚ)

end

end A130188.P2325922981020236205

namespace A130188

/-- `2^(n-2)*A059159(n+1)` -/
def P2325922981020236205.Spec : Prop :=
  ∀ n, P2325922981020236205.a n = (A130188 n : ℚ)

end A130188

/-! ## A130188.P8794551779228412166

`A000079(A007814(n+1)+n)`
-/

namespace A130188.P8794551779228412166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A007814 (n + 1) + (n : ℤ)).toNat

end

end A130188.P8794551779228412166

namespace A130188

/-- `A000079(A007814(n+1)+n)` -/
def P8794551779228412166.Spec : Prop :=
  ∀ n, P8794551779228412166.a n = A130188 n

end A130188

/-!
# A130190: Denominators of z-sequence for the Sheffer matrix (triangle) A094816 (coefficients of Poisson-Charlier polynomials).

The programs for A130190, there is no canonical definition to state claims against.
-/

/-! ## A130190.P3438243570490961001

`(n+1)*A333226(A007661(n))`
-/

namespace A130190.P3438243570490961001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A333226 (A007661 n).toNat

end

end A130190.P3438243570490961001

/-! ## A130190.P4309239802813509651

`lcm(n+1, A289236(A182522(n)))`
-/

namespace A130190.P4309239802813509651
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A289236 (A182522 n).toNat)

end

end A130190.P4309239802813509651

/-! ## A130190.P17472685040427466007

`A064538(n)/A053383(A026641(n))`
-/

namespace A130190.P17472685040427466007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064538 n : ℚ) / (A053383 (A026641 n).toNat : ℚ)

end

end A130190.P17472685040427466007

/-! ## A130190.P17101057968911701996

`A064538(n)/A091717(A003946(n))`
-/

namespace A130190.P17101057968911701996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064538 n : ℚ) / (A091717 (A003946 n).toNat : ℚ)

end

end A130190.P17101057968911701996

/-! ## A130190.P8248913622849686786

`A064538(n)/A091717(A169161(n))`
-/

namespace A130190.P8248913622849686786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064538 n : ℚ) / (A091717 (A169161 n).toNat : ℚ)

end

end A130190.P8248913622849686786

/-!
# A130191: Square of the Stirling2 matrix A048993.

The programs for A130191, there is no canonical definition to state claims against.
-/

/-! ## A130191.P3288909935302655223

`A298213(n)+A070141(A006982(n+3))+A024155(n+1)`
-/

namespace A130191.P3288909935302655223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298213 n + (A070141 (A006982 (n + 3)).toNat + A024155 (n + 1))

end

end A130191.P3288909935302655223

/-! ## A130191.P17953676720776320570

`A298213(n)+A067169(A130534(n))`
-/

namespace A130191.P17953676720776320570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298213 n + A067169 ((A130534 n).toNat + 11)

end

end A130191.P17953676720776320570

/-! ## A130191.P1595385420846181433

`A067169(A130534(n))+A004248(n)*A204330(A094587(n))`
-/

namespace A130191.P1595385420846181433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067169 ((A130534 n).toNat + 11) + A004248 n * A204330 (A094587 n).toNat

end

end A130191.P1595385420846181433

/-! ## A130191.P8159075251953370948

`A298213(n)+A067169(A097331(n))`
-/

namespace A130191.P8159075251953370948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298213 n + A067169 ((A097331 n).toNat + 11)

end

end A130191.P8159075251953370948

/-! ## A130191.P16298471813359340107

`A067169(A097331(n))+A004248(n)*A204330(A094587(n))`
-/

namespace A130191.P16298471813359340107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067169 ((A097331 n).toNat + 11) + A004248 n * A204330 (A094587 n).toNat

end

end A130191.P16298471813359340107

/-!
# A130192: Smallest k with k*nextPrime(n) > nextPrime(k*n).

The programs for A130192, there is no canonical definition to state claims against.
-/

/-! ## A130192.P4154481032848350699

`A257993(A328613(A276086(n+1)+n))`
-/

namespace A130192.P4154481032848350699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A328613 (A276086 (n + 1) + (n : ℤ)).toNat).toNat

end

end A130192.P4154481032848350699

/-!
# A130193: a(0)=1. a(n+1) = a(ceiling(n/a(n))) + 1.

The programs for A130193, the canonical program `A130193.P6813236286250787164` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130193 has offset 0).

The definition of A130193 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130193.P6813236286250787164

`1+a(ceil((n-1)/a(n-1)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130193

/-- `1+a(ceil((n-1)/a(n-1)))` -/
def P6813236286250787164.Spec : Prop :=
  ∀ n, (P6813236286250787164.a n : ℤ) = A130193 n

theorem P6813236286250787164.correct : P6813236286250787164.Spec := by
  intro n
  simp only [A130193]

end A130193

/-! ## A130193.P16425557725895245053

`a(floor((n-2)/a(n-1))+1)+1` with `a(0)=1`
-/

namespace A130193.P16425557725895245053
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (⌊((n : ℤ) - 2 : ℚ) / (a (n - 1) : ℚ)⌋ + 1).toNat + 1

end

end A130193.P16425557725895245053

namespace A130193

/-- `a(floor((n-2)/a(n-1))+1)+1` -/
def P16425557725895245053.Spec : Prop :=
  ∀ n, (P16425557725895245053.a n : ℤ) = A130193 n

end A130193

/-! ## A130193.P1518616284189318253

`1-floor(-a(ceil((n-1)/a(n-1))))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A130193.P1518616284189318253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (-a ⌈((n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌉.toNat)

end

end A130193.P1518616284189318253

namespace A130193

/-- `1-floor(-a(ceil((n-1)/a(n-1))))` -/
def P1518616284189318253.Spec : Prop :=
  ∀ n, P1518616284189318253.a n = A130193 n

end A130193

/-! ## A130193.P12431020192274235520

`A325044(a(ceil((n-1)/a(n-1))))` with `a(0)=1`
-/

namespace A130193.P12431020192274235520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A325044 (a ⌈((n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌉.toNat).toNat

end

end A130193.P12431020192274235520

namespace A130193

/-- `A325044(a(ceil((n-1)/a(n-1))))` -/
def P12431020192274235520.Spec : Prop :=
  ∀ n, P12431020192274235520.a n = A130193 n

end A130193

/-! ## A130193.P11365622491384091586

`A070939(A206916(n)+A140358(n))`
-/

namespace A130193.P11365622491384091586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A206916 n + A140358 n).toNat

end

end A130193.P11365622491384091586

namespace A130193

/-- `A070939(A206916(n)+A140358(n))` -/
def P11365622491384091586.Spec : Prop :=
  ∀ n, P11365622491384091586.a n = A130193 n

end A130193

/-! ## A130193.P3922417239292373958

`A244160(or(A106466(n), A324333(n+1)))`
-/

namespace A130193.P3922417239292373958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244160 (Int.lor (A106466 n) (A324333 (n + 1))).toNat

end

end A130193.P3922417239292373958

namespace A130193

/-- `A244160(or(A106466(n), A324333(n+1)))` -/
def P3922417239292373958.Spec : Prop :=
  ∀ n, P3922417239292373958.a n = A130193 n

end A130193

/-! ## A130193.P6194290387949412816

`A084506(A352520(n)+A073757(n+1))`
-/

namespace A130193.P6194290387949412816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084506 (A352520 n + A073757 (n + 1)).toNat

end

end A130193.P6194290387949412816

namespace A130193

/-- `A084506(A352520(n)+A073757(n+1))` -/
def P6194290387949412816.Spec : Prop :=
  ∀ n, P6194290387949412816.a n = A130193 n

end A130193

/-! ## A130193.P15720399062504958042

`A213711(A337243(A323436(n)²)+A213711(n))`
-/

namespace A130193.P15720399062504958042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213711 (A337243 (A323436 n ^ 2).toNat + A213711 n).toNat

end

end A130193.P15720399062504958042

namespace A130193

/-- `A213711(A337243(A323436(n)²)+A213711(n))` -/
def P15720399062504958042.Spec : Prop :=
  ∀ n, P15720399062504958042.a n = A130193 n

end A130193

/-! ## A130193.P10381570669246559804

`A258198(lcm(2, A007623(n+1)))`
-/

namespace A130193.P10381570669246559804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258198 (Int.lcm 2 (A007623 (n + 1)))

end

end A130193.P10381570669246559804

namespace A130193

/-- `A258198(lcm(2, A007623(n+1)))` -/
def P10381570669246559804.Spec : Prop :=
  ∀ n, P10381570669246559804.a n = A130193 n

end A130193

/-!
# A130194: Let M = lower triangular matrix with 1's on and below the main diagonal, with columns multiplied by +1, +1, -1, -1, repeated; form M^2; read across rows of resulting triangle.

The programs for A130194, the canonical program `A130194.P5389409070348600412` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130194 has offset 1).

The definition of A130194 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130194.P5389409070348600412

`A009531(C(comp[∑[n]]-n, 2)-n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130194

/-- `A009531(C(comp[∑[n]]-n, 2)-n)` -/
def P5389409070348600412.Spec : Prop :=
  ∀ n, P5389409070348600412.a n = A130194 (n + 1)

theorem P5389409070348600412.correct : P5389409070348600412.Spec := by
  intro n
  simp only [A130194, Nat.add_sub_cancel]

end A130194

/-!
# A130195: Row sums of triangle A130194.

The programs for A130195, the canonical program `A130195.P7263040017319937097` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130195 has offset 1).

The definition of A130195 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130195.P1614060366036685759

`ogf((1+2x+x^2)/(1-x+2x^2-2x^3+x^4-x^5))`
-/

namespace A130195.P1614060366036685759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -1, 2, -2, 1, -1] n

end

end A130195.P1614060366036685759

namespace A130195

/-- `ogf((1+2x+x^2)/(1-x+2x^2-2x^3+x^4-x^5))` -/
def P1614060366036685759.Spec : Prop :=
  ∀ n, P1614060366036685759.a n = A130195 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1614060366036685759.correct : P1614060366036685759.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130195, Nat.add_sub_cancel, A130195.P1614060366036685759.a, A130195.P7263040017319937097.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130195

/-! ## A130195.P7263040017319937097

`a(n-1)-2*a(n-2)+2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=2, a(3)=-2, a(4)=-1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130195

/-- `a(n-1)-2*a(n-2)+2*a(n-3)-a(n-4)+a(n-5)` -/
def P7263040017319937097.Spec : Prop :=
  ∀ n, P7263040017319937097.a n = A130195 (n + 1)

theorem P7263040017319937097.correct : P7263040017319937097.Spec := by
  intro n
  simp only [A130195, Nat.add_sub_cancel]

end A130195

/-! ## A130195.P16954938409761764781

`(4+(3+(2*(n+1)+1)*(-1)^(n+1))*(-1)^((2*(n+1)-3-(-1)^(n+1))/4))/4`
-/

namespace A130195.P16954938409761764781
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (4 + (3 + (2 * (n + 1) + 1 : ℤ) * (-1) ^ (n + 1) : ℝ) * (-1 : ℝ) ^ (((2 * (n + 1) : ℤ) - 3 - (-1) ^ (n + 1) : ℚ) / 4 : ℝ)) / 4

end

end A130195.P16954938409761764781

namespace A130195

/-- `(4+(3+(2*(n+1)+1)*(-1)^(n+1))*(-1)^((2*(n+1)-3-(-1)^(n+1))/4))/4` -/
def P16954938409761764781.Spec : Prop :=
  ∀ n, P16954938409761764781.a n = (A130195 (n + 1) : ℝ)

end A130195

/-! ## A130195.P16517246847427054956

`∑[∑[xor(n, 1-n%4)]]`
-/

namespace A130195.P16517246847427054956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (1 - ((n % 4 : ℕ) : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130195.P16517246847427054956

namespace A130195

/-- `∑[∑[xor(n, 1-n%4)]]` -/
def P16517246847427054956.Spec : Prop :=
  ∀ n, P16517246847427054956.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P5544980417559935861

`∑[∑[xor(n, 1-and(3, n))]]`
-/

namespace A130195.P5544980417559935861
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (1 - (Nat.land 3 n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130195.P5544980417559935861

namespace A130195

/-- `∑[∑[xor(n, 1-and(3, n))]]` -/
def P5544980417559935861.Spec : Prop :=
  ∀ n, P5544980417559935861.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P4646528545490088115

`a(∑[n]%2)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P4646528545490088115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a ((∑ j ∈ Finset.range (n + 1), f1 j) % 2) - a (n - 2)

end

end A130195.P4646528545490088115

namespace A130195

/-- `a(∑[n]%2)-a(n-2)` -/
def P4646528545490088115.Spec : Prop :=
  ∀ n, P4646528545490088115.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P12705329082576057855

`2-(a(n-2)+(-1)^∑[n])` with `a(0)=1, a(1)=3`
-/

namespace A130195.P12705329082576057855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 - (a (n - 2) + (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A130195.P12705329082576057855

namespace A130195

/-- `2-(a(n-2)+(-1)^∑[n])` -/
def P12705329082576057855.Spec : Prop :=
  ∀ n, P12705329082576057855.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P14686048303916438213

`2-a(n-2)-(-1)^∑[n]` with `a(0)=1, a(1)=3`
-/

namespace A130195.P14686048303916438213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 - a (n - 2) - (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130195.P14686048303916438213

namespace A130195

/-- `2-a(n-2)-(-1)^∑[n]` -/
def P14686048303916438213.Spec : Prop :=
  ∀ n, P14686048303916438213.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P10685985749756686826

`and(2, n+1)+1-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P10685985749756686826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (Nat.land 2 (n + 1) : ℤ) + (1 - a (n - 2))

end

end A130195.P10685985749756686826

namespace A130195

/-- `and(2, n+1)+1-a(n-2)` -/
def P10685985749756686826.Spec : Prop :=
  ∀ n, P10685985749756686826.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P9433795953075843726

`gcd(3, (n+2)%4)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P9433795953075843726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (Nat.gcd 3 ((n + 2) % 4) : ℤ) - a (n - 2)

end

end A130195.P9433795953075843726

namespace A130195

/-- `gcd(3, (n+2)%4)-a(n-2)` -/
def P9433795953075843726.Spec : Prop :=
  ∀ n, P9433795953075843726.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P14309813315989766246

`∏[1/a(n-2)]-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P14309813315989766246
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  1 / f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j - a (n - 2)

end

end A130195.P14309813315989766246

namespace A130195

/-- `∏[1/a(n-2)]-a(n-2)` -/
def P14309813315989766246.Spec : Prop :=
  ∀ n, P14309813315989766246.a n = (A130195 (n + 1) : ℚ)

end A130195

/-! ## A130195.P5158831757447005175

`a(and(1, a(n-1)))-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P5158831757447005175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (Int.land 1 (a (n - 1))).toNat - a (n - 2)

end

end A130195.P5158831757447005175

namespace A130195

/-- `a(and(1, a(n-1)))-a(n-2)` -/
def P5158831757447005175.Spec : Prop :=
  ∀ n, P5158831757447005175.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P10036615536271675778

`(n²+1+n)%4-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P10036615536271675778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (((n ^ 2 + 1 + n) % 4 : ℕ) : ℤ) - a (n - 2)

end

end A130195.P10036615536271675778

namespace A130195

/-- `(n²+1+n)%4-a(n-2)` -/
def P10036615536271675778.Spec : Prop :=
  ∀ n, P10036615536271675778.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P10186179285715350319

`2-(-1)^a(n-1)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P10186179285715350319
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 - (-1 : ℝ) ^ (a (n - 1)) - a (n - 2)

end

end A130195.P10186179285715350319

namespace A130195

/-- `2-(-1)^a(n-1)-a(n-2)` -/
def P10186179285715350319.Spec : Prop :=
  ∀ n, P10186179285715350319.a n = (A130195 (n + 1) : ℝ)

end A130195

/-! ## A130195.P2093537361193671615

`a(2-gcd(2, a(n-1)))-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P2093537361193671615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (2 - Int.gcd 2 (a (n - 1))) - a (n - 2)

end

end A130195.P2093537361193671615

namespace A130195

/-- `a(2-gcd(2, a(n-1)))-a(n-2)` -/
def P2093537361193671615.Spec : Prop :=
  ∀ n, P2093537361193671615.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P12949209352366541971

`a(floor(1/a(n-2))²)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P12949209352366541971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (⌊1 / (a (n - 2) : ℚ)⌋ ^ 2).toNat - a (n - 2)

end

end A130195.P12949209352366541971

namespace A130195

/-- `a(floor(1/a(n-2))²)-a(n-2)` -/
def P12949209352366541971.Spec : Prop :=
  ∀ n, P12949209352366541971.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P17252206874464033095

`∑[∑[A127630(n)]]`
-/

namespace A130195.P17252206874464033095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127630 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130195.P17252206874464033095

namespace A130195

/-- `∑[∑[A127630(n)]]` -/
def P17252206874464033095.Spec : Prop :=
  ∀ n, P17252206874464033095.a n = A130195 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17252206874464033095.correct : P17252206874464033095.Spec := by
  sequence_tactic Tactics.window7_closers_references [A130195] [A130195.P17252206874464033095.f2, A130195.P17252206874464033095.f1, A130195.P17252206874464033095.a, A130195.P7263040017319937097.a] [A127630, A127630.P15677618646820843684.a]

end A130195

/-! ## A130195.P10556435755746922559

`∑[A009531(n+1)]`
-/

namespace A130195.P10556435755746922559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130195.P10556435755746922559

namespace A130195

/-- `∑[A009531(n+1)]` -/
def P10556435755746922559.Spec : Prop :=
  ∀ n, P10556435755746922559.a n = A130195 (n + 1)

end A130195

/-! ## A130195.P8044747265359796456

`A084101(n)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A130195.P8044747265359796456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A084101 n - a (n - 2)

end

end A130195.P8044747265359796456

namespace A130195

/-- `A084101(n)-a(n-2)` -/
def P8044747265359796456.Spec : Prop :=
  ∀ n, P8044747265359796456.a n = A130195 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8044747265359796456.correct : P8044747265359796456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130195] [A130195.P8044747265359796456.a, A130195.P7263040017319937097.a] [A084101, A084101.P14610846772449528862.a]

end A130195

/-! ## A130195.P3557294398157821280

`∑[∑[A009001(A109613(n))]]`
-/

namespace A130195.P3557294398157821280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009001 (A109613 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130195.P3557294398157821280

namespace A130195

/-- `∑[∑[A009001(A109613(n))]]` -/
def P3557294398157821280.Spec : Prop :=
  ∀ n, P3557294398157821280.a n = A130195 (n + 1)

end A130195

/-!
# A130196: Period 3: repeat [1, 2, 2].

The programs for A130196, the canonical program `A130196.P7264130166430657238` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130196 has offset 0).

The definition of A130196 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130196.P7264130166430657238

`n²%3+1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130196

/-- `n²%3+1` -/
def P7264130166430657238.Spec : Prop :=
  ∀ n, (P7264130166430657238.a n : ℤ) = A130196 n

theorem P7264130166430657238.correct : P7264130166430657238.Spec := by
  intro n
  simp only [A130196]

end A130196

/-!
# A130197: Binomial transform of A130196.

The programs for A130197, the canonical program `A130197.P1298093891695330778` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130197 has offset 1).

The definition of A130197 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130197.P1298093891695330778

`2*A055248(n)-A135278(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A130197

/-- `2*A055248(n)-A135278(n)` -/
def P1298093891695330778.Spec : Prop :=
  ∀ n, P1298093891695330778.a n = A130197 (n + 1)

theorem P1298093891695330778.correct : P1298093891695330778.Spec := by
  intro n
  simp only [A130197, Nat.add_sub_cancel]

end A130197

/-! ## A130197.P9643577209823933795

`2*A055248(n)-A074909(n+1)`
-/

namespace A130197.P9643577209823933795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055248 n - A074909 (n + 1)

end

end A130197.P9643577209823933795

namespace A130197

/-- `2*A055248(n)-A074909(n+1)` -/
def P9643577209823933795.Spec : Prop :=
  ∀ n, P9643577209823933795.a n = A130197 (n + 1)

end A130197

/-! ## A130197.P5208722235027305141

`A104709(n)-A206735(n+1)`
-/

namespace A130197.P5208722235027305141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104709 n - A206735 (n + 1)

end

end A130197.P5208722235027305141

namespace A130197

/-- `A104709(n)-A206735(n+1)` -/
def P5208722235027305141.Spec : Prop :=
  ∀ n, P5208722235027305141.a n = A130197 (n + 1)

end A130197

/-! ## A130197.P2406088960444891277

`A129689(A080036(n+1))`
-/

namespace A130197.P2406088960444891277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129689 (A080036 (n + 1)).toNat

end

end A130197.P2406088960444891277

namespace A130197

/-- `A129689(A080036(n+1))` -/
def P2406088960444891277.Spec : Prop :=
  ∀ n, P2406088960444891277.a n = A130197 (n + 1)

end A130197

/-! ## A130197.P1880097255965077640

`A055248(A014132(n+1))-A071919(A014132(n+1))`
-/

namespace A130197.P1880097255965077640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 (A014132 (n + 1)).toNat - A071919 (A014132 (n + 1)).toNat

end

end A130197.P1880097255965077640

namespace A130197

/-- `A055248(A014132(n+1))-A071919(A014132(n+1))` -/
def P1880097255965077640.Spec : Prop :=
  ∀ n, P1880097255965077640.a n = A130197 (n + 1)

end A130197

/-!
# A130198: Single paradiddle. In percussion, the paradiddle is a four-note drum sticking pattern consisting of two alternating notes followed by two notes on the same hand.

The programs for A130198, the canonical program `A130198.P16515444823779795468` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130198 has offset 0).

The definition of A130198 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130198.P16515444823779795468

`a(n-8)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0, a(4)=1, a(5)=0, a(6)=1, a(7)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130198

/-- `a(n-8)` -/
def P16515444823779795468.Spec : Prop :=
  ∀ n, (P16515444823779795468.a n : ℤ) = A130198 n

theorem P16515444823779795468.correct : P16515444823779795468.Spec := by
  intro n
  simp only [A130198]

end A130198

/-!
# A130199: Evil oblong (promic) numbers.

The programs for A130199, the canonical program `A130199.P3088622024897580555` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130199 has offset 1).

The definition of A130199 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130199.P2358789379460068258

`2*A130200(n+1)`
-/

namespace A130199.P2358789379460068258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130200 (n + 1)

end

end A130199.P2358789379460068258

namespace A130199

/-- `2*A130200(n+1)` -/
def P2358789379460068258.Spec : Prop :=
  ∀ n, P2358789379460068258.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P3088622024897580555

`record[(n+1)*n*A228039(2*n+1)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A130199

/-- `record[(n+1)*n*A228039(2*n+1)]` -/
def P3088622024897580555.Spec : Prop :=
  ∀ n, P3088622024897580555.a n = A130199 (n + 1)

theorem P3088622024897580555.correct : P3088622024897580555.Spec := by
  intro n
  simp only [A130199, Nat.add_sub_cancel]

end A130199

/-! ## A130199.P8244138613742902083

`A130200(row(∑[n+1]))+A130200(n+1)`
-/

namespace A130199.P8244138613742902083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130200 (SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j)) + A130200 (n + 1)

end

end A130199.P8244138613742902083

namespace A130199

/-- `A130200(row(∑[n+1]))+A130200(n+1)` -/
def P8244138613742902083.Spec : Prop :=
  ∀ n, P8244138613742902083.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P12135427463006808689

`A130200(A000027(1+n))+A130200(n+1)`
-/

namespace A130199.P12135427463006808689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130200 (A000027 (1 + n)).toNat + A130200 (n + 1)

end

end A130199.P12135427463006808689

namespace A130199

/-- `A130200(A000027(1+n))+A130200(n+1)` -/
def P12135427463006808689.Spec : Prop :=
  ∀ n, P12135427463006808689.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P10537038913810586716

`A130200(A028310(n+1))+A130200(n+1)`
-/

namespace A130199.P10537038913810586716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130200 (A028310 (n + 1)).toNat + A130200 (n + 1)

end

end A130199.P10537038913810586716

namespace A130199

/-- `A130200(A028310(n+1))+A130200(n+1)` -/
def P10537038913810586716.Spec : Prop :=
  ∀ n, P10537038913810586716.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P1211685252837361489

`A130200(n+1)+A130200((n+1)%A000028(n+1))`
-/

namespace A130199.P1211685252837361489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130200 (n + 1) + A130200 (Int.tmod (n + 1 : ℤ) (A000028 (n + 1))).toNat

end

end A130199.P1211685252837361489

namespace A130199

/-- `A130200(n+1)+A130200((n+1)%A000028(n+1))` -/
def P1211685252837361489.Spec : Prop :=
  ∀ n, P1211685252837361489.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P5959466020377133546

`A130200(n+1)+A130200(n+1)%A006010(n+1)`
-/

namespace A130199.P5959466020377133546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130200 (n + 1) + Int.tmod (A130200 (n + 1)) (A006010 (n + 1))

end

end A130199.P5959466020377133546

namespace A130199

/-- `A130200(n+1)+A130200(n+1)%A006010(n+1)` -/
def P5959466020377133546.Spec : Prop :=
  ∀ n, P5959466020377133546.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P2156070239361269606

`filter[n²+n, A254651(#)]`
-/

namespace A130199.P2156070239361269606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A254651 (f1 j) = 1) n)

end

end A130199.P2156070239361269606

namespace A130199

/-- `filter[n²+n, A254651(#)]` -/
def P2156070239361269606.Spec : Prop :=
  ∀ n, (P2156070239361269606.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P3509263827144784718

`record[(n+1)*n*A254651(n²+n)]`
-/

namespace A130199.P3509263827144784718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n : ℤ) * A254651 (n ^ 2 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130199.P3509263827144784718

namespace A130199

/-- `record[(n+1)*n*A254651(n²+n)]` -/
def P3509263827144784718.Spec : Prop :=
  ∀ n, P3509263827144784718.a n = A130199 (n + 1)

end A130199

/-! ## A130199.P9314006313925899323

`∩[A125592(n+1), A002378(n)]`
-/

namespace A130199.P9314006313925899323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P9314006313925899323

namespace A130199

/-- `∩[A125592(n+1), A002378(n)]` -/
def P9314006313925899323.Spec : Prop :=
  ∀ n, (P9314006313925899323.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P17930447741692934616

`∩[A125592(n+1), A226023(n)]`
-/

namespace A130199.P17930447741692934616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226023 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P17930447741692934616

namespace A130199

/-- `∩[A125592(n+1), A226023(n)]` -/
def P17930447741692934616.Spec : Prop :=
  ∀ n, (P17930447741692934616.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P7868912273442917152

`∩[A125592(n+1), A302488(n)]`
-/

namespace A130199.P7868912273442917152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302488 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P7868912273442917152

namespace A130199

/-- `∩[A125592(n+1), A302488(n)]` -/
def P7868912273442917152.Spec : Prop :=
  ∀ n, (P7868912273442917152.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P10680213738693766461

`∩[A125592(n+1), A349895(n)]`
-/

namespace A130199.P10680213738693766461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349895 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P10680213738693766461

namespace A130199

/-- `∩[A125592(n+1), A349895(n)]` -/
def P10680213738693766461.Spec : Prop :=
  ∀ n, (P10680213738693766461.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P2791288509177247989

`2*∩[A001969(n+1), A000217(n)]`
-/

namespace A130199.P2791288509177247989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P2791288509177247989

namespace A130199

/-- `2*∩[A001969(n+1), A000217(n)]` -/
def P2791288509177247989.Spec : Prop :=
  ∀ n, (P2791288509177247989.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P5213115097184039216

`∩[2*A001969(n+1), A002378(n)]`
-/

namespace A130199.P5213115097184039216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P5213115097184039216

namespace A130199

/-- `∩[2*A001969(n+1), A002378(n)]` -/
def P5213115097184039216.Spec : Prop :=
  ∀ n, (P5213115097184039216.a n : ℤ) = A130199 (n + 1)

end A130199

/-! ## A130199.P7745036534710984942

`2*∩[A001969(n+1), A253145(n)]`
-/

namespace A130199.P7745036534710984942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130199.P7745036534710984942

namespace A130199

/-- `2*∩[A001969(n+1), A253145(n)]` -/
def P7745036534710984942.Spec : Prop :=
  ∀ n, (P7745036534710984942.a n : ℤ) = A130199 (n + 1)

end A130199

