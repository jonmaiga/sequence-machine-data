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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A162900: a(1)=1. For n >= 2, a(n) is the smallest integer > a(n-1) such that gcd(n, a(n)) = p^k, where p is a prime, k >= 1.

The programs for A162900, there is no canonical definition to state claims against.
-/

/-! ## A162900.P18364273225812873737

`record[A076984(n+1)*A353741(n)]`
-/

namespace A162900.P18364273225812873737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076984 (n + 1) * A353741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162900.P18364273225812873737

/-!
# A162902: An increasing sequence of alternatingly squarefree and nonsquarefree numbers.

The programs for A162902, the canonical program `A162902.P8702082304774524880` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162902 has offset 1).

The definition of A162902 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162902.P2974991687094668209

`∑[runs[A074206(n)%2]]`
-/

namespace A162902.P2974991687094668209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074206 n) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162902.P2974991687094668209

namespace A162902

/-- `∑[runs[A074206(n)%2]]` -/
def P2974991687094668209.Spec : Prop :=
  ∀ n, (P2974991687094668209.a n : ℤ) = A162902 (n + 1)

end A162902

/-! ## A162902.P19595095903901742

`∑[runs[C(A105570(n), n)]]`
-/

namespace A162902.P19595095903901742
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A105570 n).toNat n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162902.P19595095903901742

namespace A162902

/-- `∑[runs[C(A105570(n), n)]]` -/
def P19595095903901742.Spec : Prop :=
  ∀ n, (P19595095903901742.a n : ℤ) = A162902 (n + 1)

end A162902

/-! ## A162902.P5689339373412948664

`∑[runs[a(A008683(n)²)²]]` with `a(0)=1, a(1)=0`
-/

namespace A162902.P5689339373412948664
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (A008683 n ^ 2).toNat ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162902.P5689339373412948664

namespace A162902

/-- `∑[runs[a(A008683(n)²)²]]` -/
def P5689339373412948664.Spec : Prop :=
  ∀ n, (P5689339373412948664.a n : ℤ) = A162902 (n + 1)

end A162902

/-! ## A162902.P8702082304774524880

`∪[A053806(n+1), A072284(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A162902

/-- `∪[A053806(n+1), A072284(n+1)]` -/
def P8702082304774524880.Spec : Prop :=
  ∀ n, (P8702082304774524880.a n : ℤ) = A162902 (n + 1)

theorem P8702082304774524880.correct : P8702082304774524880.Spec := by
  intro n
  simp only [A162902, Nat.add_sub_cancel]

end A162902

/-! ## A162902.P7936012551382464660

`∪[comp[A008683(n+1)²+n]+1, A053806(n+1)]`
-/

namespace A162902.P7936012551382464660
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) ^ 2 + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053806 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A162902.P7936012551382464660

namespace A162902

/-- `∪[comp[A008683(n+1)²+n]+1, A053806(n+1)]` -/
def P7936012551382464660.Spec : Prop :=
  ∀ n, (P7936012551382464660.a n : ℤ) = A162902 (n + 1)

end A162902

/-! ## A162902.P1930372051903120492

`∪[A072284(n+1), comp[n-A008683(n+1)²]+2]`
-/

namespace A162902.P1930372051903120492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072284 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A008683 (n + 1) ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A162902.P1930372051903120492

namespace A162902

/-- `∪[A072284(n+1), comp[n-A008683(n+1)²]+2]` -/
def P1930372051903120492.Spec : Prop :=
  ∀ n, (P1930372051903120492.a n : ℤ) = A162902 (n + 1)

end A162902

/-! ## A162902.P10256612087367567426

`record[(n+1)*Δ[char[A005117(n+1)]]²]`
-/

namespace A162902.P10256612087367567426
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162902.P10256612087367567426

namespace A162902

/-- `record[(n+1)*Δ[char[A005117(n+1)]]²]` -/
def P10256612087367567426.Spec : Prop :=
  ∀ n, P10256612087367567426.a n = A162902 (n + 1)

end A162902

/-! ## A162902.P1931760602829912358

`∑[runs[char[∏{p}[n, #]]]]`
-/

namespace A162902.P1931760602829912358
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), p

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162902.P1931760602829912358

namespace A162902

/-- `∑[runs[char[∏{p}[n, #]]]]` -/
def P1931760602829912358.Spec : Prop :=
  ∀ n, (P1931760602829912358.a n : ℤ) = A162902 (n + 1)

end A162902

/-!
# A162903: a(n) = A162531(n)/11.

The programs for A162903, there is no canonical definition to state claims against.
-/

/-! ## A162903.P18392082892801944032

`A162531(n+1)/11`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A162903.P18392082892801944032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162531 (n + 1) : ℚ) / 11

end

end A162903.P18392082892801944032

/-! ## A162903.P2345531399009624258

`record[A033677(11*(n+1))]`
-/

namespace A162903.P2345531399009624258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (11 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162903.P2345531399009624258

/-! ## A162903.P5823304937025589031

`A033677(A162531(1+n))`
-/

namespace A162903.P5823304937025589031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A162531 (1 + n)).toNat

end

end A162903.P5823304937025589031

/-! ## A162903.P6626544065310502969

`eq[11, A033676(A168104(n))]`
-/

namespace A162903.P6626544065310502969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A168104 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162903.P6626544065310502969

/-! ## A162903.P4029253988831678802

`A162348(2*A162531(n+1))`
-/

namespace A162903.P4029253988831678802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (2 * A162531 (n + 1)).toNat

end

end A162903.P4029253988831678802

/-! ## A162903.P1935030267321178172

`eq[A028310(n), A033677(A168104(n))]`
-/

namespace A162903.P1935030267321178172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A168104 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162903.P1935030267321178172

/-! ## A162903.P9938197960969306071

`eq[A033677(A168104(n)), A254667(n)]`
-/

namespace A162903.P9938197960969306071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A168104 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162903.P9938197960969306071

/-! ## A162903.P5962803650164103964

`eq[A033677(A168104(n)), A233583(n+1)]`
-/

namespace A162903.P5962803650164103964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A168104 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162903.P5962803650164103964

/-!
# A162904: Primes 2 less than a tetrahedral number.

The programs for A162904, there is no canonical definition to state claims against.
-/

/-! ## A162904.P119646073293509141

`p?[C(n, 3)-2]`
-/

namespace A162904.P119646073293509141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 3 : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162904.P119646073293509141

/-! ## A162904.P10360215694352625671

`p?[∑[∑[n]]-2]`
-/

namespace A162904.P10360215694352625671
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162904.P10360215694352625671

/-! ## A162904.P4966775743838938223

`filter[n+∑[∑[2+n]], A010051(#)]`
-/

namespace A162904.P4966775743838938223
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j) = 1) n)

end

end A162904.P4966775743838938223

/-! ## A162904.P6882067160543571786

`filter[A166830(n+1), A355937(#)]`
-/

namespace A162904.P6882067160543571786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166830 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A162904.P6882067160543571786

/-!
# A162905: Primes of form p^2-6, p also a prime.

The programs for A162905, there is no canonical definition to state claims against.
-/

/-! ## A162905.P2842080905206523750

`A137270(n+1)²-6`
-/

namespace A162905.P2842080905206523750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137270 (n + 1) ^ 2 - 6

end

end A162905.P2842080905206523750

/-! ## A162905.P13209567237835411312

`p?[p?[2*n+1]²-6]`
-/

namespace A162905.P13209567237835411312
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) ^ 2 : ℤ) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162905.P13209567237835411312

/-! ## A162905.P13708965359675007098

`p?[A247395(n)-7]`
-/

namespace A162905.P13708965359675007098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247395 n - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162905.P13708965359675007098

/-! ## A162905.P126152249161787282

`p?[A166010(n+1)-2]`
-/

namespace A162905.P126152249161787282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166010 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162905.P126152249161787282

/-! ## A162905.P2919818999207890147

`p?[A182200(n+1)-3]`
-/

namespace A162905.P2919818999207890147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182200 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162905.P2919818999207890147

/-!
# A162906: a(n) = n - A081707(n).

The programs for A162906, the canonical program `A162906.P6107126863955034378` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162906 has offset 1).

The definition of A162906 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1-A081707(n+1)` (program `A162906.P6107126863955034378`, by `A162906.P6107126863955034378.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A162906.P6107126863955034378

`n+1-A081707(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A162906

/-- `n+1-A081707(n+1)` -/
def P6107126863955034378.Spec : Prop :=
  ∀ n, P6107126863955034378.a n = A162906 (n + 1)

theorem P6107126863955034378.correct : P6107126863955034378.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel]

end A162906

/-! ## A162906.P4029301771100249797

`n+1+A001222(n+1)-A000005(n+1)`
-/

namespace A162906.P4029301771100249797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A001222 (n + 1) - A000005 (n + 1)

end

end A162906.P4029301771100249797

namespace A162906

/-- `n+1+A001222(n+1)-A000005(n+1)` -/
def P4029301771100249797.Spec : Prop :=
  ∀ n, P4029301771100249797.a n = A162906 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4029301771100249797.correct : P4029301771100249797.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel, A162906.P4029301771100249797.a, A162906.P6107126863955034378.a, A000005, A000005.P16091521709108585461.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A081707, A081707.P11488317504414789232.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162906

/-! ## A162906.P11360713651700641875

`∑{e}[n+1, #]+n+1-∏{e}[n+1, #+1]`
-/

namespace A162906.P11360713651700641875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + ((n + 1 : ℤ) - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ))

end

end A162906.P11360713651700641875

namespace A162906

/-- `∑{e}[n+1, #]+n+1-∏{e}[n+1, #+1]` -/
def P11360713651700641875.Spec : Prop :=
  ∀ n, P11360713651700641875.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P8116524148620898782

`1-A081707(n+1)+n`
-/

namespace A162906.P8116524148620898782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A081707 (n + 1) + (n : ℤ)

end

end A162906.P8116524148620898782

namespace A162906

/-- `1-A081707(n+1)+n` -/
def P8116524148620898782.Spec : Prop :=
  ∀ n, P8116524148620898782.a n = A162906 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8116524148620898782.correct : P8116524148620898782.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel, A162906.P8116524148620898782.a, A162906.P6107126863955034378.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162906

/-! ## A162906.P16315692166249996453

`A049820(n+1)+∑{e}[n+1, #]`
-/

namespace A162906.P16315692166249996453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A162906.P16315692166249996453

namespace A162906

/-- `A049820(n+1)+∑{e}[n+1, #]` -/
def P16315692166249996453.Spec : Prop :=
  ∀ n, P16315692166249996453.a n = A162906 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16315692166249996453.correct : P16315692166249996453.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel, A162906.P16315692166249996453.f1, A162906.P16315692166249996453.a, A162906.P6107126863955034378.a, A049820, A049820.P9428372222244335888.a, A081707, A081707.P11488317504414789232.a, A000005, A000005.P16091521709108585461.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162906

/-! ## A162906.P8617893211348781131

`n-∑{d}[n+1, floor(atan(A001221(#)))]`
-/

namespace A162906.P8617893211348781131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ d ∈ Nat.divisors (f1 n), ⌊Real.arctan (A001221 d : ℝ)⌋

end

end A162906.P8617893211348781131

namespace A162906

/-- `n-∑{d}[n+1, floor(atan(A001221(#)))]` -/
def P8617893211348781131.Spec : Prop :=
  ∀ n, P8617893211348781131.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P13485857338509178907

`n-A023443(A081707(n+1))`
-/

namespace A162906.P13485857338509178907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 (A081707 (n + 1)).toNat

end

end A162906.P13485857338509178907

namespace A162906

/-- `n-A023443(A081707(n+1))` -/
def P13485857338509178907.Spec : Prop :=
  ∀ n, P13485857338509178907.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P15534970820624974721

`A049820(n+1)+A001222(n+1)`
-/

namespace A162906.P15534970820624974721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) + A001222 (n + 1)

end

end A162906.P15534970820624974721

namespace A162906

/-- `A049820(n+1)+A001222(n+1)` -/
def P15534970820624974721.Spec : Prop :=
  ∀ n, P15534970820624974721.a n = A162906 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15534970820624974721.correct : P15534970820624974721.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel, A162906.P15534970820624974721.a, A162906.P6107126863955034378.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A049820, A049820.P9428372222244335888.a, A081707, A081707.P11488317504414789232.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162906

/-! ## A162906.P4847282196206998414

`A064800(n+1)-A000005(n+1)`
-/

namespace A162906.P4847282196206998414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064800 (n + 1) - A000005 (n + 1)

end

end A162906.P4847282196206998414

namespace A162906

/-- `A064800(n+1)-A000005(n+1)` -/
def P4847282196206998414.Spec : Prop :=
  ∀ n, P4847282196206998414.a n = A162906 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4847282196206998414.correct : P4847282196206998414.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel, A162906.P4847282196206998414.a, A162906.P6107126863955034378.a, A000005, A000005.P16091521709108585461.a, A064800, A064800.P9178262813478475092.a, A081707, A081707.P11488317504414789232.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162906

/-! ## A162906.P11434652802911824306

`A075254(n+1)-A140255(n+1)`
-/

namespace A162906.P11434652802911824306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (n + 1) - A140255 (n + 1)

end

end A162906.P11434652802911824306

namespace A162906

/-- `A075254(n+1)-A140255(n+1)` -/
def P11434652802911824306.Spec : Prop :=
  ∀ n, P11434652802911824306.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P18085617360346430212

`1-A324191(A046523(n+1))+n`
-/

namespace A162906.P18085617360346430212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A324191 (A046523 (n + 1)).toNat + (n : ℤ)

end

end A162906.P18085617360346430212

namespace A162906

/-- `1-A324191(A046523(n+1))+n` -/
def P18085617360346430212.Spec : Prop :=
  ∀ n, P18085617360346430212.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P18198584064608113558

`A073093(n+1)-A000005(n+1)+n`
-/

namespace A162906.P18198584064608113558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1) - A000005 (n + 1) + (n : ℤ)

end

end A162906.P18198584064608113558

namespace A162906

/-- `A073093(n+1)-A000005(n+1)+n` -/
def P18198584064608113558.Spec : Prop :=
  ∀ n, P18198584064608113558.a n = A162906 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18198584064608113558.correct : P18198584064608113558.Spec := by
  intro n
  simp only [A162906, Nat.add_sub_cancel, A162906.P18198584064608113558.a, A162906.P6107126863955034378.a, A000005, A000005.P16091521709108585461.a, A073093, A073093.P258081957281391684.a, A081707, A081707.P11488317504414789232.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162906

/-! ## A162906.P12138372918196576480

`n-∑{d}[n+1, A014963(#)%A020639(#)]`
-/

namespace A162906.P12138372918196576480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A014963 d) (A020639 d)

end

end A162906.P12138372918196576480

namespace A162906

/-- `n-∑{d}[n+1, A014963(#)%A020639(#)]` -/
def P12138372918196576480.Spec : Prop :=
  ∀ n, P12138372918196576480.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P4578829297275834753

`A001222(n+1)+1+n-Δ[A006218(n)]`
-/

namespace A162906.P4578829297275834753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + 1 + (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A162906.P4578829297275834753

namespace A162906

/-- `A001222(n+1)+1+n-Δ[A006218(n)]` -/
def P4578829297275834753.Spec : Prop :=
  ∀ n, P4578829297275834753.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P10295452862960099757

`Δ[A022559(n)]-A000005(n+1)+1+n`
-/

namespace A162906.P10295452862960099757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000005 (n + 1) + 1 + (n : ℤ)

end

end A162906.P10295452862960099757

namespace A162906

/-- `Δ[A022559(n)]-A000005(n+1)+1+n` -/
def P10295452862960099757.Spec : Prop :=
  ∀ n, P10295452862960099757.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P4725701623831853041

`∑{d}[n+1, A000010(#)-1]+A001222(n+1)`
-/

namespace A162906.P4725701623831853041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d - 1) + A001222 (n + 1)

end

end A162906.P4725701623831853041

namespace A162906

/-- `∑{d}[n+1, A000010(#)-1]+A001222(n+1)` -/
def P4725701623831853041.Spec : Prop :=
  ∀ n, P4725701623831853041.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P2859687258340817079

`val(A165825(n+1), 4)+1+n-Δ[A006218(n)]`
-/

namespace A162906.P2859687258340817079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A165825 (n + 1)).toNat 4 + 1 + n : ℤ) - (f1 (n + 1) - f1 n)

end

end A162906.P2859687258340817079

namespace A162906

/-- `val(A165825(n+1), 4)+1+n-Δ[A006218(n)]` -/
def P2859687258340817079.Spec : Prop :=
  ∀ n, P2859687258340817079.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P6452892896283368897

`A001222(n+1)+1-A320111(2*(n+1))+n`
-/

namespace A162906.P6452892896283368897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + 1 - A320111 (2 * (n + 1)) + (n : ℤ)

end

end A162906.P6452892896283368897

namespace A162906

/-- `A001222(n+1)+1-A320111(2*(n+1))+n` -/
def P6452892896283368897.Spec : Prop :=
  ∀ n, P6452892896283368897.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P2570831521627873172

`A000005(A061142(n+1))-A000005(n+1)+n`
-/

namespace A162906.P2570831521627873172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A061142 (n + 1)).toNat - A000005 (n + 1) + (n : ℤ)

end

end A162906.P2570831521627873172

namespace A162906

/-- `A000005(A061142(n+1))-A000005(n+1)+n` -/
def P2570831521627873172.Spec : Prop :=
  ∀ n, P2570831521627873172.a n = A162906 (n + 1)

end A162906

/-! ## A162906.P15349831800783457983

`A000005(A068794(n+1))-A000005(n+1)+n`
-/

namespace A162906.P15349831800783457983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A068794 (n + 1)).toNat - A000005 (n + 1) + (n : ℤ)

end

end A162906.P15349831800783457983

namespace A162906

/-- `A000005(A068794(n+1))-A000005(n+1)+n` -/
def P15349831800783457983.Spec : Prop :=
  ∀ n, P15349831800783457983.a n = A162906 (n + 1)

end A162906

/-!
# A162907: Sum of all numbers from tau(n) to sigma(n).

The programs for A162907, the canonical program `A162907.P12652388002457214541` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162907 has offset 1).

The definition of A162907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162907.P12652388002457214541

`A000217(A000203(n+1))-A000217(A000005(n+1)-1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A162907

/-- `A000217(A000203(n+1))-A000217(A000005(n+1)-1)` -/
def P12652388002457214541.Spec : Prop :=
  ∀ n, P12652388002457214541.a n = A162907 (n + 1)

theorem P12652388002457214541.correct : P12652388002457214541.Spec := by
  intro n
  simp only [A162907, Nat.add_sub_cancel]

end A162907

/-! ## A162907.P14302459694905911370

`A184387(n+1)-A066446(n+1)`
-/

namespace A162907.P14302459694905911370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184387 (n + 1) - A066446 (n + 1)

end

end A162907.P14302459694905911370

namespace A162907

/-- `A184387(n+1)-A066446(n+1)` -/
def P14302459694905911370.Spec : Prop :=
  ∀ n, P14302459694905911370.a n = A162907 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14302459694905911370.correct : P14302459694905911370.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162907] [A162907.P14302459694905911370.a, A162907.P12652388002457214541.a] []

end A162907

/-! ## A162907.P18092129559734151845

`A184387(n+1)-A000217(A000005(n+1)-1)`
-/

namespace A162907.P18092129559734151845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184387 (n + 1) - A000217 (A000005 (n + 1) - 1).toNat

end

end A162907.P18092129559734151845

namespace A162907

/-- `A184387(n+1)-A000217(A000005(n+1)-1)` -/
def P18092129559734151845.Spec : Prop :=
  ∀ n, P18092129559734151845.a n = A162907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18092129559734151845.correct : P18092129559734151845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162907] [A162907.P18092129559734151845.a, A162907.P12652388002457214541.a] [A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000217, A000217.P10269402890581615239.a, A184387, A184387.P7123974566523732080.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A162907

/-! ## A162907.P147342374612945542

`A000005(n+1)+A184387(n+1)-A184389(n+1)`
-/

namespace A162907.P147342374612945542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A184387 (n + 1) - A184389 (n + 1))

end

end A162907.P147342374612945542

namespace A162907

/-- `A000005(n+1)+A184387(n+1)-A184389(n+1)` -/
def P147342374612945542.Spec : Prop :=
  ∀ n, P147342374612945542.a n = A162907 (n + 1)

end A162907

/-! ## A162907.P5686537077448741025

`A184387(n+1)+A184389(n+1)-A035116(n+1)`
-/

namespace A162907.P5686537077448741025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184387 (n + 1) + (A184389 (n + 1) - A035116 (n + 1))

end

end A162907.P5686537077448741025

namespace A162907

/-- `A184387(n+1)+A184389(n+1)-A035116(n+1)` -/
def P5686537077448741025.Spec : Prop :=
  ∀ n, P5686537077448741025.a n = A162907 (n + 1)

end A162907

/-! ## A162907.P8536520204753329028

`A000217(A000203(n+1))-A066446(n+1)`
-/

namespace A162907.P8536520204753329028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000203 (n + 1)).toNat - A066446 (n + 1)

end

end A162907.P8536520204753329028

namespace A162907

/-- `A000217(A000203(n+1))-A066446(n+1)` -/
def P8536520204753329028.Spec : Prop :=
  ∀ n, P8536520204753329028.a n = A162907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8536520204753329028.correct : P8536520204753329028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162907] [A162907.P8536520204753329028.a, A162907.P12652388002457214541.a] [A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000217, A000217.P10269402890581615239.a, A066446, A066446.P5739828571146208619.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A162907

/-! ## A162907.P8430049428878883170

`A000217(∑{d}[n+1, #])-A000217(A032741(n+1))`
-/

namespace A162907.P8430049428878883170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (∑ d ∈ Nat.divisors (f1 n), d) - A000217 (A032741 (n + 1)).toNat

end

end A162907.P8430049428878883170

namespace A162907

/-- `A000217(∑{d}[n+1, #])-A000217(A032741(n+1))` -/
def P8430049428878883170.Spec : Prop :=
  ∀ n, P8430049428878883170.a n = A162907 (n + 1)

end A162907

/-!
# A162908: Pairs of central divisors of A089229(n).

The programs for A162908, there is no canonical definition to state claims against.
-/

/-! ## A162908.P1137577912976587921

`A180501(A213742(n))+A097283(n+1)`
-/

namespace A162908.P1137577912976587921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180501 (A213742 n).toNat + A097283 (n + 1)

end

end A162908.P1137577912976587921

/-! ## A162908.P10534891624318934537

`A001511(A016825(n)*A289081(n+1))`
-/

namespace A162908.P10534891624318934537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A016825 n * A289081 (n + 1)).toNat

end

end A162908.P10534891624318934537

/-! ## A162908.P9094446900012828507

`A124762(A000048(n))+A000005(n+3)`
-/

namespace A162908.P9094446900012828507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124762 (A000048 n).toNat + A000005 (n + 3)

end

end A162908.P9094446900012828507

/-! ## A162908.P1910207098129189318

`A010060(A341722(n))+A000005(n+3)`
-/

namespace A162908.P1910207098129189318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A341722 n).toNat + A000005 (n + 3)

end

end A162908.P1910207098129189318

/-! ## A162908.P10509372284808616960

`A353475(A322188(n))+A181819(n+3)`
-/

namespace A162908.P10509372284808616960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353475 (A322188 n).toNat + A181819 (n + 3)

end

end A162908.P10509372284808616960

/-!
# A162909: Numerators of Bird tree fractions.

The programs for A162909, the canonical program `A162909.P4760727200634389971` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162909 has offset 1).

The definition of A162909 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A059893, A258746, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A162909.P4760727200634389971

`A002487(A059893(A258746(n+1)))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A162909

/-- `A002487(A059893(A258746(n+1)))` -/
def P4760727200634389971.Spec : Prop :=
  ∀ n, P4760727200634389971.a n = A162909 (n + 1)

theorem P4760727200634389971.correct : P4760727200634389971.Spec := by
  intro n
  simp only [A162909, Nat.add_sub_cancel]

end A162909

/-! ## A162909.P2054351107274660605

`A002487(A258996(A059893(n+1)))`
-/

namespace A162909.P2054351107274660605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A258996 (A059893 (n + 1)).toNat).toNat

end

end A162909.P2054351107274660605

namespace A162909

/-- `A002487(A258996(A059893(n+1)))` -/
def P2054351107274660605.Spec : Prop :=
  ∀ n, P2054351107274660605.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P4936884010613476599

`A245326(A003188(n+1))`
-/

namespace A162909.P4936884010613476599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245326 (A003188 (n + 1)).toNat

end

end A162909.P4936884010613476599

namespace A162909

/-- `A245326(A003188(n+1))` -/
def P4936884010613476599.Spec : Prop :=
  ∀ n, P4936884010613476599.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P15371110325213067791

`A071766(A180201(n+1))`
-/

namespace A162909.P15371110325213067791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (A180201 (n + 1)).toNat

end

end A162909.P15371110325213067791

namespace A162909

/-- `A071766(A180201(n+1))` -/
def P15371110325213067791.Spec : Prop :=
  ∀ n, P15371110325213067791.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P6573276426390177186

`A071585(A279645(n+1))`
-/

namespace A162909.P6573276426390177186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071585 (A279645 (n + 1)).toNat

end

end A162909.P6573276426390177186

namespace A162909

/-- `A071585(A279645(n+1))` -/
def P6573276426390177186.Spec : Prop :=
  ∀ n, P6573276426390177186.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P529320567884236043

`A229742(A154436(n+1))`
-/

namespace A162909.P529320567884236043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (A154436 (n + 1)).toNat

end

end A162909.P529320567884236043

namespace A162909

/-- `A229742(A154436(n+1))` -/
def P529320567884236043.Spec : Prop :=
  ∀ n, P529320567884236043.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P1390084969684819293

`A245325(A233280(n+1))`
-/

namespace A162909.P1390084969684819293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245325 (A233280 (n + 1)).toNat

end

end A162909.P1390084969684819293

namespace A162909

/-- `A245325(A233280(n+1))` -/
def P1390084969684819293.Spec : Prop :=
  ∀ n, P1390084969684819293.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P9736653336494334581

`A245328(A341915(n+1))`
-/

namespace A162909.P9736653336494334581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245328 (A341915 (n + 1)).toNat

end

end A162909.P9736653336494334581

namespace A162909

/-- `A245328(A341915(n+1))` -/
def P9736653336494334581.Spec : Prop :=
  ∀ n, P9736653336494334581.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P15173380473680979245

`A007305(A258746(n+1)+1)`
-/

namespace A162909.P15173380473680979245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007305 (A258746 (n + 1) + 1).toNat

end

end A162909.P15173380473680979245

namespace A162909

/-- `A007305(A258746(n+1)+1)` -/
def P15173380473680979245.Spec : Prop :=
  ∀ n, P15173380473680979245.a n = A162909 (n + 1)

end A162909

/-! ## A162909.P15194654907481615125

`A287732(A258996(n+1)+1)`
-/

namespace A162909.P15194654907481615125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287732 (A258996 (n + 1) + 1).toNat

end

end A162909.P15194654907481615125

namespace A162909

/-- `A287732(A258996(n+1)+1)` -/
def P15194654907481615125.Spec : Prop :=
  ∀ n, P15194654907481615125.a n = A162909 (n + 1)

end A162909

/-!
# A162910: Denominators of Bird tree fractions.

The programs for A162910, the canonical program `A162910.P10176663424386777526` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162910 has offset 1).

The definition of A162910 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A059893, A258746, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A162910.P10176663424386777526

`A002487(1+A059893(A258746(n+1)))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A162910

/-- `A002487(1+A059893(A258746(n+1)))` -/
def P10176663424386777526.Spec : Prop :=
  ∀ n, P10176663424386777526.a n = A162910 (n + 1)

theorem P10176663424386777526.correct : P10176663424386777526.Spec := by
  intro n
  simp only [A162910, Nat.add_sub_cancel]

end A162910

/-! ## A162910.P4790247236471708239

`A002487(1+A258996(A059893(n+1)))`
-/

namespace A162910.P4790247236471708239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (1 + A258996 (A059893 (n + 1)).toNat).toNat

end

end A162910.P4790247236471708239

namespace A162910

/-- `A002487(1+A258996(A059893(n+1)))` -/
def P4790247236471708239.Spec : Prop :=
  ∀ n, P4790247236471708239.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P9511242741134865842

`A071585(A363674(n))`
-/

namespace A162910.P9511242741134865842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071585 (A363674 n).toNat

end

end A162910.P9511242741134865842

namespace A162910

/-- `A071585(A363674(n))` -/
def P9511242741134865842.Spec : Prop :=
  ∀ n, P9511242741134865842.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P4751247004304699640

`A071766(A154436(n+1))`
-/

namespace A162910.P4751247004304699640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (A154436 (n + 1)).toNat

end

end A162910.P4751247004304699640

namespace A162910

/-- `A071766(A154436(n+1))` -/
def P4751247004304699640.Spec : Prop :=
  ∀ n, P4751247004304699640.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P2198901106002932162

`A245325(A003188(n+1))`
-/

namespace A162910.P2198901106002932162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245325 (A003188 (n + 1)).toNat

end

end A162910.P2198901106002932162

namespace A162910

/-- `A245325(A003188(n+1))` -/
def P2198901106002932162.Spec : Prop :=
  ∀ n, P2198901106002932162.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P17688056505831533202

`A229742(A180201(n+1))`
-/

namespace A162910.P17688056505831533202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (A180201 (n + 1)).toNat

end

end A162910.P17688056505831533202

namespace A162910

/-- `A229742(A180201(n+1))` -/
def P17688056505831533202.Spec : Prop :=
  ∀ n, P17688056505831533202.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P14367338483561573991

`A245326(A233280(n+1))`
-/

namespace A162910.P14367338483561573991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245326 (A233280 (n + 1)).toNat

end

end A162910.P14367338483561573991

namespace A162910

/-- `A245326(A233280(n+1))` -/
def P14367338483561573991.Spec : Prop :=
  ∀ n, P14367338483561573991.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P11172000265392886277

`A245327(A341915(n+1))`
-/

namespace A162910.P11172000265392886277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245327 (A341915 (n + 1)).toNat

end

end A162910.P11172000265392886277

namespace A162910

/-- `A245327(A341915(n+1))` -/
def P11172000265392886277.Spec : Prop :=
  ∀ n, P11172000265392886277.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P18401237994843818696

`A007305(A165199(n+1)+1)`
-/

namespace A162910.P18401237994843818696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007305 (A165199 (n + 1) + 1).toNat

end

end A162910.P18401237994843818696

namespace A162910

/-- `A007305(A165199(n+1)+1)` -/
def P18401237994843818696.Spec : Prop :=
  ∀ n, P18401237994843818696.a n = A162910 (n + 1)

end A162910

/-! ## A162910.P4593892689087892220

`A287731(A258996(n+1)+1)`
-/

namespace A162910.P4593892689087892220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287731 (A258996 (n + 1) + 1).toNat

end

end A162910.P4593892689087892220

namespace A162910

/-- `A287731(A258996(n+1)+1)` -/
def P4593892689087892220.Spec : Prop :=
  ∀ n, P4593892689087892220.a n = A162910 (n + 1)

end A162910

/-!
# A162911: Numerators of drib tree fractions, where drib is the bit-reversal permutation tree of the Bird tree.

The programs for A162911, the canonical program `A162911.P13044090797899104373` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162911 has offset 1).

The definition of A162911 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A258996, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A162911.P13044090797899104373

`A002487(A258996(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A162911

/-- `A002487(A258996(n+1))` -/
def P13044090797899104373.Spec : Prop :=
  ∀ n, P13044090797899104373.a n = A162911 (n + 1)

theorem P13044090797899104373.correct : P13044090797899104373.Spec := by
  intro n
  simp only [A162911, Nat.add_sub_cancel]

end A162911

/-! ## A162911.P8102660864938811123

`A020650(A154438(1+n))`
-/

namespace A162911.P8102660864938811123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020650 (A154438 (1 + n)).toNat

end

end A162911.P8102660864938811123

namespace A162911

/-- `A020650(A154438(1+n))` -/
def P8102660864938811123.Spec : Prop :=
  ∀ n, P8102660864938811123.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P7312303048791561588

`A020651(A284460(1+n))`
-/

namespace A162911.P7312303048791561588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020651 (A284460 (1 + n)).toNat

end

end A162911.P7312303048791561588

namespace A162911

/-- `A020651(A284460(1+n))` -/
def P7312303048791561588.Spec : Prop :=
  ∀ n, P7312303048791561588.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P10395068947009561880

`A245328(A153153(n+1))`
-/

namespace A162911.P10395068947009561880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245328 (A153153 (n + 1)).toNat

end

end A162911.P10395068947009561880

namespace A162911

/-- `A245328(A153153(n+1))` -/
def P10395068947009561880.Spec : Prop :=
  ∀ n, P10395068947009561880.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P8875784025869062806

`A245327(A231550(n+1))`
-/

namespace A162911.P8875784025869062806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245327 (A231550 (n + 1)).toNat

end

end A162911.P8875784025869062806

namespace A162911

/-- `A245327(A231550(n+1))` -/
def P8875784025869062806.Spec : Prop :=
  ∀ n, P8875784025869062806.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P16882074630936755534

`A268087(n+1)-A162912(n+1)`
-/

namespace A162911.P16882074630936755534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268087 (n + 1) - A162912 (n + 1)

end

end A162911.P16882074630936755534

namespace A162911

/-- `A268087(n+1)-A162912(n+1)` -/
def P16882074630936755534.Spec : Prop :=
  ∀ n, P16882074630936755534.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P6798583774934614165

`A268087(n+1)-A020650(A284460(n+1))`
-/

namespace A162911.P6798583774934614165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268087 (n + 1) - A020650 (A284460 (n + 1)).toNat

end

end A162911.P6798583774934614165

namespace A162911

/-- `A268087(n+1)-A020650(A284460(n+1))` -/
def P6798583774934614165.Spec : Prop :=
  ∀ n, P6798583774934614165.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P16162184692100286738

`A071766(A180201(A180201(A335858(n+1))))`
-/

namespace A162911.P16162184692100286738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (A180201 (A180201 (A335858 (n + 1)).toNat).toNat).toNat

end

end A162911.P16162184692100286738

namespace A162911

/-- `A071766(A180201(A180201(A335858(n+1))))` -/
def P16162184692100286738.Spec : Prop :=
  ∀ n, P16162184692100286738.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P12208743180551097099

`A162912(A334998(n+1))`
-/

namespace A162911.P12208743180551097099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162912 (A334998 (n + 1)).toNat

end

end A162911.P12208743180551097099

namespace A162911

/-- `A162912(A334998(n+1))` -/
def P12208743180551097099.Spec : Prop :=
  ∀ n, P12208743180551097099.a n = A162911 (n + 1)

end A162911

/-! ## A162911.P16290589858329268606

`A162909(A059893(n+1))`
-/

namespace A162911.P16290589858329268606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162909 (A059893 (n + 1)).toNat

end

end A162911.P16290589858329268606

namespace A162911

/-- `A162909(A059893(n+1))` -/
def P16290589858329268606.Spec : Prop :=
  ∀ n, P16290589858329268606.a n = A162911 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16290589858329268606.correct : P16290589858329268606.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162911] [A162911.P16290589858329268606.a, A162911.P13044090797899104373.a] []

end A162911

/-!
# A162912: Denominators of drib tree fractions, where drib is the bit-reversal permutation tree of the Bird tree.

The programs for A162912, the canonical program `A162912.P15780371086772788936` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162912 has offset 1).

The definition of A162912 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A258996, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A162912.P15780371086772788936

`A002487(1+A258996(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A162912

/-- `A002487(1+A258996(n+1))` -/
def P15780371086772788936.Spec : Prop :=
  ∀ n, P15780371086772788936.a n = A162912 (n + 1)

theorem P15780371086772788936.correct : P15780371086772788936.Spec := by
  intro n
  simp only [A162912, Nat.add_sub_cancel]

end A162912

/-! ## A162912.P8255680432395787729

`A020651(A154438(1+n))`
-/

namespace A162912.P8255680432395787729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020651 (A154438 (1 + n)).toNat

end

end A162912.P8255680432395787729

namespace A162912

/-- `A020651(A154438(1+n))` -/
def P8255680432395787729.Spec : Prop :=
  ∀ n, P8255680432395787729.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P9853625127407302511

`A020650(A284460(1+n))`
-/

namespace A162912.P9853625127407302511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020650 (A284460 (1 + n)).toNat

end

end A162912.P9853625127407302511

namespace A162912

/-- `A020650(A284460(1+n))` -/
def P9853625127407302511.Spec : Prop :=
  ∀ n, P9853625127407302511.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P13085390616365033952

`A002487(A332769(n+1))`
-/

namespace A162912.P13085390616365033952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A332769 (n + 1)).toNat

end

end A162912.P13085390616365033952

namespace A162912

/-- `A002487(A332769(n+1))` -/
def P13085390616365033952.Spec : Prop :=
  ∀ n, P13085390616365033952.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P3491632221596673894

`A245327(A153153(n+1))`
-/

namespace A162912.P3491632221596673894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245327 (A153153 (n + 1)).toNat

end

end A162912.P3491632221596673894

namespace A162912

/-- `A245327(A153153(n+1))` -/
def P3491632221596673894.Spec : Prop :=
  ∀ n, P3491632221596673894.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P13761900769085895164

`A245328(A231550(n+1))`
-/

namespace A162912.P13761900769085895164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245328 (A231550 (n + 1)).toNat

end

end A162912.P13761900769085895164

namespace A162912

/-- `A245328(A231550(n+1))` -/
def P13761900769085895164.Spec : Prop :=
  ∀ n, P13761900769085895164.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P14220466475196438470

`abs(A005590(A179888(n+1)))`
-/

namespace A162912.P14220466475196438470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A005590 (A179888 (n + 1)).toNat|

end

end A162912.P14220466475196438470

namespace A162912

/-- `abs(A005590(A179888(n+1)))` -/
def P14220466475196438470.Spec : Prop :=
  ∀ n, P14220466475196438470.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P14075231245134479005

`A268087(2*(n+1))-A268087(n+1)`
-/

namespace A162912.P14075231245134479005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268087 (2 * (n + 1)) - A268087 (n + 1)

end

end A162912.P14075231245134479005

namespace A162912

/-- `A268087(2*(n+1))-A268087(n+1)` -/
def P14075231245134479005.Spec : Prop :=
  ∀ n, P14075231245134479005.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P14114368149720052919

`A229742(A180201(A059893(n+1)))`
-/

namespace A162912.P14114368149720052919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (A180201 (A059893 (n + 1)).toNat).toNat

end

end A162912.P14114368149720052919

namespace A162912

/-- `A229742(A180201(A059893(n+1)))` -/
def P14114368149720052919.Spec : Prop :=
  ∀ n, P14114368149720052919.a n = A162912 (n + 1)

end A162912

/-! ## A162912.P7422488811736560988

`A268087(n+1)-A020651(A284460(n+1))`
-/

namespace A162912.P7422488811736560988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268087 (n + 1) - A020651 (A284460 (n + 1)).toNat

end

end A162912.P7422488811736560988

namespace A162912

/-- `A268087(n+1)-A020651(A284460(n+1))` -/
def P7422488811736560988.Spec : Prop :=
  ∀ n, P7422488811736560988.a n = A162912 (n + 1)

end A162912

/-!
# A162915: Absolute values of the first differences of A162908.

The programs for A162915, there is no canonical definition to state claims against.
-/

/-! ## A162915.P6593489838898101752

`abs(Δ[A162908(1+n)])`
-/

namespace A162915.P6593489838898101752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A162915.P6593489838898101752

/-! ## A162915.P8319214224070431491

`A000188(Δ[A162908(1+n)]²)`
-/

namespace A162915.P8319214224070431491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A162915.P8319214224070431491

/-! ## A162915.P5193615785673959442

`A000194(Δ[A162908(1+n)]²)`
-/

namespace A162915.P5193615785673959442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A162915.P5193615785673959442

/-! ## A162915.P17414055501974280830

`A000196(Δ[A162908(n+1)]²)`
-/

namespace A162915.P17414055501974280830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A162915.P17414055501974280830

/-! ## A162915.P2346236865440100837

`A033677(Δ[A162908(n+1)]²)`
-/

namespace A162915.P2346236865440100837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A162915.P2346236865440100837

/-! ## A162915.P15474683267649009060

`gcd(Δ[A162908(n+1)], A000038(n))`
-/

namespace A162915.P15474683267649009060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A000038 n)

end

end A162915.P15474683267649009060

/-! ## A162915.P14035761698786570520

`∑{d}[Δ[A162908(n+1)], A000010(#)]`
-/

namespace A162915.P14035761698786570520
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162908 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A162915.P14035761698786570520

/-!
# A162917: Numbers n which are not in A161983.

The programs for A162917, the canonical program `A162917.P5952952200221241721` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162917 has offset 1).

The definition of A162917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162917.P8013111291522634357

`lt[0, row(n)%2]`
-/

namespace A162917.P8013111291522634357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A162917.P8013111291522634357

namespace A162917

/-- `lt[0, row(n)%2]` -/
def P8013111291522634357.Spec : Prop :=
  ∀ n, (P8013111291522634357.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P3252054741556306610

`eq[1, gcd(2, row(n))]`
-/

namespace A162917.P3252054741556306610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.triRow n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162917.P3252054741556306610

namespace A162917

/-- `eq[1, gcd(2, row(n))]` -/
def P3252054741556306610.Spec : Prop :=
  ∀ n, (P3252054741556306610.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P2592571307928361896

`lt[0, and(1, row(n))]`
-/

namespace A162917.P2592571307928361896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.triRow n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A162917.P2592571307928361896

namespace A162917

/-- `lt[0, and(1, row(n))]` -/
def P2592571307928361896.Spec : Prop :=
  ∀ n, (P2592571307928361896.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P4178772354495080547

`eq[1, and(1, row(n))]`
-/

namespace A162917.P4178772354495080547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.triRow n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162917.P4178772354495080547

namespace A162917

/-- `eq[1, and(1, row(n))]` -/
def P4178772354495080547.Spec : Prop :=
  ∀ n, (P4178772354495080547.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P7192855508736824239

`lt[(-1)^row(n), 1]`
-/

namespace A162917.P7192855508736824239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.triRow n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A162917.P7192855508736824239

namespace A162917

/-- `lt[(-1)^row(n), 1]` -/
def P7192855508736824239.Spec : Prop :=
  ∀ n, (P7192855508736824239.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P576470388927356302

`eq[1, row(n)²%8]`
-/

namespace A162917.P576470388927356302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n ^ 2 % 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162917.P576470388927356302

namespace A162917

/-- `eq[1, row(n)²%8]` -/
def P576470388927356302.Spec : Prop :=
  ∀ n, (P576470388927356302.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P16205779181386790182

`lt[1, -(T(n-1,k)+T(n-1,k-1))]` with `a(0)=-2`
-/

namespace A162917.P16205779181386790182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f2 =>
  -(SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A162917.P16205779181386790182

namespace A162917

/-- `lt[1, -(T(n-1,k)+T(n-1,k-1))]` -/
def P16205779181386790182.Spec : Prop :=
  ∀ n, (P16205779181386790182.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P14443101909516350862

`round(sqrt(1+n))²+n`
-/

namespace A162917.P14443101909516350862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (1 + n : ℝ)) ^ 2 + (n : ℤ)

end

end A162917.P14443101909516350862

namespace A162917

/-- `round(sqrt(1+n))²+n` -/
def P14443101909516350862.Spec : Prop :=
  ∀ n, P14443101909516350862.a n = A162917 (n + 1)

end A162917

/-! ## A162917.P655416073748444568

`lt[1-(T(n-1,k)+T(n-1,k-1)), 2]` with `a(0)=2`
-/

namespace A162917.P655416073748444568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - (SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A162917.P655416073748444568

namespace A162917

/-- `lt[1-(T(n-1,k)+T(n-1,k-1)), 2]` -/
def P655416073748444568.Spec : Prop :=
  ∀ n, (P655416073748444568.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P9879977471396841830

`comp[lcm(2, round(sqrt(2*n)))+n]`
-/

namespace A162917.P9879977471396841830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A162917.P9879977471396841830

namespace A162917

/-- `comp[lcm(2, round(sqrt(2*n)))+n]` -/
def P9879977471396841830.Spec : Prop :=
  ∀ n, (P9879977471396841830.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P6986125396982300568

`eq[0, round(sqrt(2*(n+1)))%2]`
-/

namespace A162917.P6986125396982300568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162917.P6986125396982300568

namespace A162917

/-- `eq[0, round(sqrt(2*(n+1)))%2]` -/
def P6986125396982300568.Spec : Prop :=
  ∀ n, (P6986125396982300568.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P3010561034798597998

`lt[round(sqrt(2*n+1))%2, 1]`
-/

namespace A162917.P3010561034798597998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A162917.P3010561034798597998

namespace A162917

/-- `lt[round(sqrt(2*n+1))%2, 1]` -/
def P3010561034798597998.Spec : Prop :=
  ∀ n, (P3010561034798597998.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P4026637218980597992

`eq[0, and(1, round(sqrt(2*(n+1))))]`
-/

namespace A162917.P4026637218980597992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162917.P4026637218980597992

namespace A162917

/-- `eq[0, and(1, round(sqrt(2*(n+1))))]` -/
def P4026637218980597992.Spec : Prop :=
  ∀ n, (P4026637218980597992.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P10048197006990857797

`lt[and(1, round(sqrt(2*n+1))), 1]`
-/

namespace A162917.P10048197006990857797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A162917.P10048197006990857797

namespace A162917

/-- `lt[and(1, round(sqrt(2*n+1))), 1]` -/
def P10048197006990857797.Spec : Prop :=
  ∀ n, (P10048197006990857797.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P13443247929268750936

`fp[a(n-1)+2*n]²+n` with `a(0)=0`
-/

namespace A162917.P13443247929268750936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 + n

end

end A162917.P13443247929268750936

namespace A162917

/-- `fp[a(n-1)+2*n]²+n` -/
def P13443247929268750936.Spec : Prop :=
  ∀ n, (P13443247929268750936.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P5952952200221241721

`A066182(a(n-1)+2)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162917

/-- `A066182(a(n-1)+2)` -/
def P5952952200221241721.Spec : Prop :=
  ∀ n, P5952952200221241721.a n = A162917 (n + 1)

theorem P5952952200221241721.correct : P5952952200221241721.Spec := by
  intro n
  simp only [A162917, Nat.add_sub_cancel]

end A162917

/-! ## A162917.P6371338197956225403

`comp[A161983(n)]`
-/

namespace A162917.P6371338197956225403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161983 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A162917.P6371338197956225403

namespace A162917

/-- `comp[A161983(n)]` -/
def P6371338197956225403.Spec : Prop :=
  ∀ n, (P6371338197956225403.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P9123422660991499068

`lt[T(n,k-1)-T(n-1,k), 1]` with `a(0)=1`
-/

namespace A162917.P9123422660991499068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triLeft f1 n - SequenceMachineLib.triUp f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A162917.P9123422660991499068

namespace A162917

/-- `lt[T(n,k-1)-T(n-1,k), 1]` -/
def P9123422660991499068.Spec : Prop :=
  ∀ n, (P9123422660991499068.a n : ℤ) = A162917 (n + 1)

end A162917

/-! ## A162917.P17309990850823487540

`A116942(Δ[n²])`
-/

namespace A162917.P17309990850823487540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116942 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A162917.P17309990850823487540

namespace A162917

/-- `A116942(Δ[n²])` -/
def P17309990850823487540.Spec : Prop :=
  ∀ n, P17309990850823487540.a n = A162917 (n + 1)

end A162917

/-!
# A162918: Natural numbers n such that there are s and w satisfying 0 < s < w and 2*s + 5*w = n.

The programs for A162918, there is no canonical definition to state claims against.
-/

/-! ## A162918.P13994378471889488723

`A123122(1+n)+12`
-/

namespace A162918.P13994378471889488723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123122 (1 + n) + 12

end

end A162918.P13994378471889488723

/-!
# A162920: Number of reduced words of length n in Coxeter group on 3 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162920, there is no canonical definition to state claims against.
-/

/-! ## A162920.P10124939110835440655

`∑[∑[A008486(A116732(n))]]`
-/

namespace A162920.P10124939110835440655
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A116732 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162920.P10124939110835440655

/-! ## A162920.P16206357604084849452

`A008486(A135431(n)+A116732(n))`
-/

namespace A162920.P16206357604084849452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A135431 n + A116732 n).toNat

end

end A162920.P16206357604084849452

/-! ## A162920.P18263741491637026463

`(A290398(n)-A194511(A290398(n)))/2`
-/

namespace A162920.P18263741491637026463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290398 n - A194511 (A290398 n).toNat : ℚ) / 2

end

end A162920.P18263741491637026463

/-! ## A162920.P7581844336092058505

`A194511(3*A290398(n))`
-/

namespace A162920.P7581844336092058505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194511 (3 * A290398 n).toNat

end

end A162920.P7581844336092058505

/-!
# A162921: Number of reduced words of length n in Coxeter group on 4 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162921, there is no canonical definition to state claims against.
-/

/-! ## A162921.P14493197565796363057

`A070095(A007097(n+1))+A001411(n)`
-/

namespace A162921.P14493197565796363057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070095 (A007097 (n + 1)).toNat + A001411 n

end

end A162921.P14493197565796363057

/-! ## A162921.P11142600068088906686

`A063108(n+1)+A005599(A080069(n))`
-/

namespace A162921.P11142600068088906686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063108 (n + 1) + A005599 (A080069 n).toNat

end

end A162921.P11142600068088906686

/-!
# A162922: Square array read by antidiagonals: m is the a(n,m)th positive integer among those which are coprime to n. Or a(n,m) = 0 if m and n are not coprime.

The programs for A162922, the canonical program `A162922.P8127739163089234868` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162922 has offset 1).

The definition of A162922 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162922.P8127739163089234868

`A054431(n+1)*A275257(A038722(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A162922

/-- `A054431(n+1)*A275257(A038722(n+1))` -/
def P8127739163089234868.Spec : Prop :=
  ∀ n, P8127739163089234868.a n = A162922 (n + 1)

theorem P8127739163089234868.correct : P8127739163089234868.Spec := by
  intro n
  simp only [A162922, Nat.add_sub_cancel]

end A162922

/-! ## A162922.P3813339308197835380

`A054431(n+1)*A275257(A002024(n+1)²-n)`
-/

namespace A162922.P3813339308197835380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054431 (n + 1) * A275257 (A002024 (n + 1) ^ 2 - (n : ℤ)).toNat

end

end A162922.P3813339308197835380

namespace A162922

/-- `A054431(n+1)*A275257(A002024(n+1)²-n)` -/
def P3813339308197835380.Spec : Prop :=
  ∀ n, P3813339308197835380.a n = A162922 (n + 1)

end A162922

/-! ## A162922.P13470602614679520228

`and(A002260(n+1), A104895(A226234(n)))`
-/

namespace A162922.P13470602614679520228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002260 (n + 1)) (A104895 (A226234 n).toNat)

end

end A162922.P13470602614679520228

namespace A162922

/-- `and(A002260(n+1), A104895(A226234(n)))` -/
def P13470602614679520228.Spec : Prop :=
  ∀ n, P13470602614679520228.a n = A162922 (n + 1)

end A162922

/-! ## A162922.P16638822617177242705

`A176079(n+1)^A144438(n+1)+1`
-/

namespace A162922.P16638822617177242705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176079 (n + 1) : ℚ) ^ (A144438 (n + 1) : ℤ) + 1

end

end A162922.P16638822617177242705

namespace A162922

/-- `A176079(n+1)^A144438(n+1)+1` -/
def P16638822617177242705.Spec : Prop :=
  ∀ n, P16638822617177242705.a n = (A162922 (n + 1) : ℚ)

end A162922

/-! ## A162922.P11518038365902879190

`A127093(C(n, A022463(n+1)+2)+n+1)`
-/

namespace A162922.P11518038365902879190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127093 (Nat.choose n (A022463 (n + 1) + 2).toNat + n + 1)

end

end A162922.P11518038365902879190

namespace A162922

/-- `A127093(C(n, A022463(n+1)+2)+n+1)` -/
def P11518038365902879190.Spec : Prop :=
  ∀ n, P11518038365902879190.a n = A162922 (n + 1)

end A162922

/-!
# A162923: Numbers k such that the equation sigma(sigma(x)) = k has no solutions.

The programs for A162923, the canonical program `A162923.P2258807770550946497` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162923 has offset 1).

The definition of A162923 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162923.P3168891817913795396

`comp[A070286(n+1)-1]+1`
-/

namespace A162923.P3168891817913795396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070286 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A162923.P3168891817913795396

namespace A162923

/-- `comp[A070286(n+1)-1]+1` -/
def P3168891817913795396.Spec : Prop :=
  ∀ n, (P3168891817913795396.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P2258807770550946497

`comp[A000203(A000203(n+1))-1]+1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162923

/-- `comp[A000203(A000203(n+1))-1]+1` -/
def P2258807770550946497.Spec : Prop :=
  ∀ n, (P2258807770550946497.a n : ℤ) = A162923 (n + 1)

theorem P2258807770550946497.correct : P2258807770550946497.Spec := by
  intro n
  simp only [A162923, Nat.add_sub_cancel]

end A162923

/-! ## A162923.P16931573049668046323

`comp[A000203(n+1)*A175192(n+1)]`
-/

namespace A162923.P16931573049668046323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) * A175192 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A162923.P16931573049668046323

namespace A162923

/-- `comp[A000203(n+1)*A175192(n+1)]` -/
def P16931573049668046323.Spec : Prop :=
  ∀ n, (P16931573049668046323.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P14156300080025658047

`lt[A286011(n+2), 2]+2`
-/

namespace A162923.P14156300080025658047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286011 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A162923.P14156300080025658047

namespace A162923

/-- `lt[A286011(n+2), 2]+2` -/
def P14156300080025658047.Spec : Prop :=
  ∀ n, (P14156300080025658047.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P8258431867476806610

`eq[1, A000010(A286011(n+2)+1)]+2`
-/

namespace A162923.P8258431867476806610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A286011 (n + 2) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A162923.P8258431867476806610

namespace A162923

/-- `eq[1, A000010(A286011(n+2)+1)]+2` -/
def P8258431867476806610.Spec : Prop :=
  ∀ n, (P8258431867476806610.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P3716106603486070729

`comp[∑{d}[∑{d}[n, #], #]]`
-/

namespace A162923.P3716106603486070729
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A162923.P3716106603486070729

namespace A162923

/-- `comp[∑{d}[∑{d}[n, #], #]]` -/
def P3716106603486070729.Spec : Prop :=
  ∀ n, (P3716106603486070729.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P5475615666152646219

`eq[0, char[∑{d}[∑{d}[n, #], #]]]`
-/

namespace A162923.P5475615666152646219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f5 n), d

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f4 n), d

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162923.P5475615666152646219

namespace A162923

/-- `eq[0, char[∑{d}[∑{d}[n, #], #]]]` -/
def P5475615666152646219.Spec : Prop :=
  ∀ n, (P5475615666152646219.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P9364655491149633115

`lt[char[∑{d}[∑{d}[n, #], #]]+1, 2]`
-/

namespace A162923.P9364655491149633115
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f4 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f5 j) n

end

end A162923.P9364655491149633115

namespace A162923

/-- `lt[char[∑{d}[∑{d}[n, #], #]]+1, 2]` -/
def P9364655491149633115.Spec : Prop :=
  ∀ n, (P9364655491149633115.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P5778266188805870183

`comp[∑[A111408(n)]-1]+1`
-/

namespace A162923.P5778266188805870183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111408 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A162923.P5778266188805870183

namespace A162923

/-- `comp[∑[A111408(n)]-1]+1` -/
def P5778266188805870183.Spec : Prop :=
  ∀ n, (P5778266188805870183.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P1502099357573495934

`comp[A051027(n+1)-1]+1`
-/

namespace A162923.P1502099357573495934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A162923.P1502099357573495934

namespace A162923

/-- `comp[A051027(n+1)-1]+1` -/
def P1502099357573495934.Spec : Prop :=
  ∀ n, (P1502099357573495934.a n : ℤ) = A162923 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1502099357573495934.correct : P1502099357573495934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162923] [A162923.P1502099357573495934.f1, A162923.P1502099357573495934.a, A162923.P2258807770550946497.f1, A162923.P2258807770550946497.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051027, A051027.P5984083100296461897.a]

end A162923

/-! ## A162923.P8517940388770071913

`comp[∑[A111408(n)]-A111408(n)]`
-/

namespace A162923.P8517940388770071913
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111408 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A111408 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A162923.P8517940388770071913

namespace A162923

/-- `comp[∑[A111408(n)]-A111408(n)]` -/
def P8517940388770071913.Spec : Prop :=
  ∀ n, (P8517940388770071913.a n : ℤ) = A162923 (n + 1)

end A162923

/-! ## A162923.P9085155919044924357

`eq[char[A051027(n+1)], A000007(n)]`
-/

namespace A162923.P9085155919044924357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A162923.P9085155919044924357

namespace A162923

/-- `eq[char[A051027(n+1)], A000007(n)]` -/
def P9085155919044924357.Spec : Prop :=
  ∀ n, (P9085155919044924357.a n : ℤ) = A162923 (n + 1)

end A162923

/-!
# A162924: Denominators of fractions converging to square root 3 satisfying: a(n)=1/a(n-1)+1/a(n-2)+ 1/a(n-3) or numerators of reciprocal satisfying: a(n)=1/(a(n-1)+ a(n-2)+ a(n-3)) with a(1,2,3)= 1.

The programs for A162924, there is no canonical definition to state claims against.
-/

/-! ## A162924.P6852056686100745907

`A018641(∏{e}[floor(n-atan(n))!, #+1])`
-/

namespace A162924.P6852056686100745907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018641 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A162924.P6852056686100745907

/-! ## A162924.P16597904705767952098

`ceil(A057993(n)/∑[2-xor(1, n%3)])`
-/

namespace A162924.P16597904705767952098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.xor 1 (n % 3) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A057993 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)⌉

end

end A162924.P16597904705767952098

/-! ## A162924.P5904054796646460556

`A108729(A193296(n))`
-/

namespace A162924.P5904054796646460556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108729 (A193296 n).toNat

end

end A162924.P5904054796646460556

/-!
# A162925: Number of reduced words of length n in Coxeter group on 5 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162925, there is no canonical definition to state claims against.
-/

/-! ## A162925.P3219611502015309581

`A238419(n)+record[A199571(n)]`
-/

namespace A162925.P3219611502015309581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238419 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162925.P3219611502015309581

/-! ## A162925.P7318186884160165712

`A003947(n)-A341980(A018007(n))`
-/

namespace A162925.P7318186884160165712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003947 n - A341980 ((A018007 n).toNat + 78)

end

end A162925.P7318186884160165712

/-!
# A162926: Numerators of fractions converging to square root 3 satisfying: a(n)=1/a(n-1)+1/a(n-2)+ 1/a(n-3) or denominators of reciprocal satisfying: a(n)=1/(a(n-1)+ a(n-2)+ a(n-3)) with a(1,2,3)= 1.

The programs for A162926, there is no canonical definition to state claims against.
-/

/-! ## A162926.P10860225996044218344

`A274201(A027677(n+1))`
-/

namespace A162926.P10860225996044218344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274201 (A027677 (n + 1)).toNat

end

end A162926.P10860225996044218344

/-! ## A162926.P420200594969933286

`or(1, A274201(A006330(n)))`
-/

namespace A162926.P420200594969933286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A274201 (A006330 n).toNat)

end

end A162926.P420200594969933286

/-!
# A162930: Primes that can be written as a sum of a positive square and a positive cube in more than one way.

The programs for A162930, there is no canonical definition to state claims against.
-/

/-! ## A162930.P16609784875040737175

`∩[A054402(n+1), A066649(n+1)]`
-/

namespace A162930.P16609784875040737175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P16609784875040737175

/-! ## A162930.P7567355368828589053

`∩[A055393(n+1), A066649(n+1)]`
-/

namespace A162930.P7567355368828589053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P7567355368828589053

/-! ## A162930.P16783586934445871967

`p?[A054402(n+1)]`
-/

namespace A162930.P16783586934445871967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162930.P16783586934445871967

/-! ## A162930.P13774134992184333686

`p?[A055393(n+1)]`
-/

namespace A162930.P13774134992184333686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162930.P13774134992184333686

/-! ## A162930.P7004913589848869696

`∩[A054402(n+1), A109515(n+1)]`
-/

namespace A162930.P7004913589848869696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P7004913589848869696

/-! ## A162930.P16745849906990454480

`∩[A055393(n+1), A109515(n+1)]`
-/

namespace A162930.P16745849906990454480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P16745849906990454480

/-! ## A162930.P16434120749205940490

`∩[A009087(n+1), A054402(n+1)]`
-/

namespace A162930.P16434120749205940490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P16434120749205940490

/-! ## A162930.P2309223288075272284

`∩[A054402(n+1), A042990(n)]`
-/

namespace A162930.P2309223288075272284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042990 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P2309223288075272284

/-! ## A162930.P1131444632119424913

`∩[A055393(n+1), A042990(n)]`
-/

namespace A162930.P1131444632119424913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042990 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P1131444632119424913

/-! ## A162930.P6284358100447546048

`∩[A045311(n+1), A054402(n+1)]`
-/

namespace A162930.P6284358100447546048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045311 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P6284358100447546048

/-! ## A162930.P1844269468771007436

`∩[A049551(n+1), A054402(n+1)]`
-/

namespace A162930.P1844269468771007436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049551 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P1844269468771007436

/-! ## A162930.P9320117855539166332

`∩[A049551(n+1), A055393(n+1)]`
-/

namespace A162930.P9320117855539166332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049551 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P9320117855539166332

/-! ## A162930.P7770096122893236269

`∩[A054402(n+1), A061345(n)]`
-/

namespace A162930.P7770096122893236269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P7770096122893236269

/-! ## A162930.P17985822190569129482

`∩[A000040(n+1), A054402(n+1)]`
-/

namespace A162930.P17985822190569129482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P17985822190569129482

/-! ## A162930.P15861997355780175501

`∩[A000430(n+1), A054402(n+1)]`
-/

namespace A162930.P15861997355780175501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P15861997355780175501

/-! ## A162930.P13195880184968560731

`∩[A000040(n+1), A055393(n+1)]`
-/

namespace A162930.P13195880184968560731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P13195880184968560731

/-! ## A162930.P17261077212182159261

`∩[A004139(n+1), A054402(n+1)]`
-/

namespace A162930.P17261077212182159261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P17261077212182159261

/-! ## A162930.P5808081544675993312

`∩[A004139(n+1), A055393(n+1)]`
-/

namespace A162930.P5808081544675993312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P5808081544675993312

/-! ## A162930.P4874440535607018656

`∩[A006005(n+1), A054402(n+1)]`
-/

namespace A162930.P4874440535607018656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P4874440535607018656

/-! ## A162930.P11227226624530738173

`∩[A008578(n+1), A054402(n+1)]`
-/

namespace A162930.P11227226624530738173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162930.P11227226624530738173

/-!
# A162932: a(n) = A053445(n-2) - A053445(n-4).

The programs for A162932, there is no canonical definition to state claims against.
-/

/-! ## A162932.P15139293820462432866

`A053445(n+4)-A053445(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A162932.P15139293820462432866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053445 (n + 4) - A053445 (n + 2)

end

end A162932.P15139293820462432866

/-! ## A162932.P15169527156206182346

`A000041(n+6)-2*A000041(n+5)+2*A000041(n+3)-A000041(n+2)`
-/

namespace A162932.P15169527156206182346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 6) - 2 * A000041 (n + 5) + 2 * A000041 (n + 3) - A000041 (n + 2)

end

end A162932.P15169527156206182346

/-! ## A162932.P3592526651994965280

`A072380(n+2)+A072380(n+3)`
-/

namespace A162932.P3592526651994965280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072380 (n + 2) + A072380 (n + 3)

end

end A162932.P3592526651994965280

/-! ## A162932.P5253529269153368899

`∑[A081094(n+1)+A081094(n+2)]`
-/

namespace A162932.P5253529269153368899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081094 (n + 1) + A081094 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162932.P5253529269153368899

/-! ## A162932.P13223381775588991506

`Δ[A008483(5+n)]`
-/

namespace A162932.P13223381775588991506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (5 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162932.P13223381775588991506

/-! ## A162932.P5015259258512822223

`Δ[A165652(5+n)]`
-/

namespace A162932.P5015259258512822223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165652 (5 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162932.P5015259258512822223

/-! ## A162932.P8485127339100022012

`Δ[A026796(8+n)]`
-/

namespace A162932.P8485127339100022012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (8 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162932.P8485127339100022012

/-! ## A162932.P4274417803279033375

`A002865(n+3)-A096373(n+3)`
-/

namespace A162932.P4274417803279033375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (n + 3) - A096373 (n + 3)

end

end A162932.P4274417803279033375

/-! ## A162932.P6916345942813787184

`Δ[A199086(A027379(n+1)+1)]`
-/

namespace A162932.P6916345942813787184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199086 (A027379 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162932.P6916345942813787184

/-! ## A162932.P7398645593098894691

`Δ[A199086(A055998(n+1)+1)]`
-/

namespace A162932.P7398645593098894691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199086 (A055998 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162932.P7398645593098894691

/-!
# A162934: Shift sequence A162932 twice then subtract from the original sequence.

The programs for A162934, there is no canonical definition to state claims against.
-/

/-! ## A162934.P9487428518296803388

`Δ[Δ[Δ[A320689(3+n)]]]`
-/

namespace A162934.P9487428518296803388
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320689 (3 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P9487428518296803388

/-! ## A162934.P9340937248389451899

`Δ[Δ[A046663(A167614(1+n))]]`
-/

namespace A162934.P9340937248389451899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046663 (A167614 (1 + n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P9340937248389451899

/-! ## A162934.P4277548527851010815

`Δ[Δ[A046663(A000217(n+3))]]`
-/

namespace A162934.P4277548527851010815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046663 (A000217 (n + 3)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P4277548527851010815

/-! ## A162934.P16221040431452044998

`Δ[A008483(n+5)-A008483(n+3)]`
-/

namespace A162934.P16221040431452044998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (n + 5) - A008483 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P16221040431452044998

/-! ## A162934.P2048683577775026512

`Δ[A165652(n+5)-A165652(n+3)]`
-/

namespace A162934.P2048683577775026512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165652 (n + 5) - A165652 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P2048683577775026512

/-! ## A162934.P13951366323941842997

`Δ[A026796(n+8)-A026796(n+6)]`
-/

namespace A162934.P13951366323941842997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (n + 8) - A026796 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P13951366323941842997

/-! ## A162934.P17278209730288172724

`Δ[A008483(n+5)-A026796(A020715(n))]`
-/

namespace A162934.P17278209730288172724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (n + 5) - A026796 (A020715 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162934.P17278209730288172724

/-! ## A162934.P12586875429110651536

`A162932(n+6)-Δ[A026796(A020715(n))]`
-/

namespace A162934.P12586875429110651536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (A020715 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162932 (n + 6) - (f1 (n + 1) - f1 n)

end

end A162934.P12586875429110651536

/-! ## A162934.P213876153560345702

`A162932(n+6)-(A072380(n+1)+A072380(n))`
-/

namespace A162934.P213876153560345702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162932 (n + 6) - (A072380 (n + 1) + A072380 n)

end

end A162934.P213876153560345702

/-!
# A162935: Highly composite numbers (A002182) with property that the next highly composite number is more than 3/2 times greater.

The programs for A162935, there is no canonical definition to state claims against.
-/

/-! ## A162935.P5256043374638989043

`∏[∏{p}[A277196(n), #]]`
-/

namespace A162935.P5256043374638989043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277196 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162935.P5256043374638989043

/-! ## A162935.P9855891722918005302

`∏[∏{p}[A007093(n)+1, #]]`
-/

namespace A162935.P9855891722918005302
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162935.P9855891722918005302

/-! ## A162935.P1728257882109267027

`∏[∏{p}[A090563(n+1), #]]`
-/

namespace A162935.P1728257882109267027
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090563 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162935.P1728257882109267027

/-! ## A162935.P15083286744749056859

`∏[∏{p}[A102453(n+1), #]]`
-/

namespace A162935.P15083286744749056859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102453 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162935.P15083286744749056859

/-!
# A162936: Highly composite numbers (A002182) whose following highly composite number is at least 3/2 times greater.

The programs for A162936, there is no canonical definition to state claims against.
-/

/-! ## A162936.P16616024618101089574

`∩[A095849(n+1), A272576(n)]`
-/

namespace A162936.P16616024618101089574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095849 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272576 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162936.P16616024618101089574

/-! ## A162936.P13277579109061371343

`record[A002182(n+1)%A008486(A054481(n+2))]`
-/

namespace A162936.P13277579109061371343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002182 (n + 1)) (A008486 (A054481 (n + 2)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162936.P13277579109061371343

/-! ## A162936.P15536934796987872405

`record[A340840(n+1)%A008486(A054481(n+2))]`
-/

namespace A162936.P15536934796987872405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340840 (n + 1)) (A008486 (A054481 (n + 2)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162936.P15536934796987872405

/-! ## A162936.P15688808411232056890

`A073348(A036484(n))`
-/

namespace A162936.P15688808411232056890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073348 (A036484 n).toNat

end

end A162936.P15688808411232056890

/-! ## A162936.P6457977895119011816

`filter[A095849(n+1), A188082(#)]`
-/

namespace A162936.P6457977895119011816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188082 (f1 j).toNat = 1) n)

end

end A162936.P6457977895119011816

/-!
# A162937: Number of reduced words of length n in Coxeter group on 6 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162937, there is no canonical definition to state claims against.
-/

/-! ## A162937.P17076622425126164563

`A188188(A026709(2*n+1))-A056811(2*n+1)`
-/

namespace A162937.P17076622425126164563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188188 (A026709 (2 * n + 1)).toNat - A056811 (2 * n + 1)

end

end A162937.P17076622425126164563

/-!
# A162938: A 2-based alternate sum over the numbers from 0 to the n-th nonprime.

The programs for A162938, there is no canonical definition to state claims against.
-/

/-! ## A162938.P1290461380462871061

`A113497(comp[Δ[A007504(n)]]+2)-1`
-/

namespace A162938.P1290461380462871061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P1290461380462871061

/-! ## A162938.P9151495928872789962

`A113497(comp[p?[A259153(n)]]+2)-1`
-/

namespace A162938.P9151495928872789962
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P9151495928872789962

/-! ## A162938.P3680858055569370031

`A113497(comp[A000040(1+n)]+2)-1`
-/

namespace A162938.P3680858055569370031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P3680858055569370031

/-! ## A162938.P9303475072455147516

`A113497(comp[A078701(n+1)]+2)-1`
-/

namespace A162938.P9303475072455147516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P9303475072455147516

/-! ## A162938.P9551018235665656046

`A113497(comp[A119288(n+1)]+2)-1`
-/

namespace A162938.P9551018235665656046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119288 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P9551018235665656046

/-! ## A162938.P7246971386316442156

`A113497(comp[A006530(n+2)]+2)-1`
-/

namespace A162938.P7246971386316442156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P7246971386316442156

/-! ## A162938.P17906034649961112834

`A113497(comp[A020639(n+2)]+2)-1`
-/

namespace A162938.P17906034649961112834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P17906034649961112834

/-! ## A162938.P15864233519611978444

`A141468(n+1)+A162888(n+1)+1`
-/

namespace A162938.P15864233519611978444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + (A162888 (n + 1) + 1)

end

end A162938.P15864233519611978444

/-! ## A162938.P10947285273627633544

`A113497(comp[record[A014963(n+2)]]+2)-1`
-/

namespace A162938.P10947285273627633544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P10947285273627633544

/-! ## A162938.P8005796910037805572

`A113497(comp[record[A000010(n+1)+1]]+2)-1`
-/

namespace A162938.P8005796910037805572
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) - 1

end

end A162938.P8005796910037805572

/-!
# A162939: A 1-based alternate sum over the numbers from 0 to prime(n).

The programs for A162939, the canonical program `A162939.P6704992617817560624` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162939 has offset 1).

The definition of A162939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162939.P6704992617817560624

`A014682(A000040(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162939

/-- `A014682(A000040(n+1))` -/
def P6704992617817560624.Spec : Prop :=
  ∀ n, P6704992617817560624.a n = A162939 (n + 1)

theorem P6704992617817560624.correct : P6704992617817560624.Spec := by
  intro n
  simp only [A162939, Nat.add_sub_cancel]

end A162939

/-! ## A162939.P10103558585839171314

`record[A339964(2*n+1)+n]`
-/

namespace A162939.P10103558585839171314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339964 (2 * n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P10103558585839171314

namespace A162939

/-- `record[A339964(2*n+1)+n]` -/
def P10103558585839171314.Spec : Prop :=
  ∀ n, P10103558585839171314.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P7706678392215437110

`record[A001414(2*n+1)+1+n]`
-/

namespace A162939.P7706678392215437110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (2 * n + 1) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P7706678392215437110

namespace A162939

/-- `record[A001414(2*n+1)+1+n]` -/
def P7706678392215437110.Spec : Prop :=
  ∀ n, P7706678392215437110.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P15735144030413416802

`record[A008472(2*n+1)+n+1]`
-/

namespace A162939.P15735144030413416802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (2 * n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P15735144030413416802

namespace A162939

/-- `record[A008472(2*n+1)+n+1]` -/
def P15735144030413416802.Spec : Prop :=
  ∀ n, P15735144030413416802.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P14170312620375935138

`record[A006530(2*n+1)+(n+1)%(2*n+1)]`
-/

namespace A162939.P14170312620375935138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * n + 1) + (((n + 1) % (2 * n + 1) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P14170312620375935138

namespace A162939

/-- `record[A006530(2*n+1)+(n+1)%(2*n+1)]` -/
def P14170312620375935138.Spec : Prop :=
  ∀ n, P14170312620375935138.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P4447857533882471980

`A014682(Δ[A007504(n)])`
-/

namespace A162939.P4447857533882471980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (f1 (n + 1) - f1 n).toNat

end

end A162939.P4447857533882471980

namespace A162939

/-- `A014682(Δ[A007504(n)])` -/
def P4447857533882471980.Spec : Prop :=
  ∀ n, P4447857533882471980.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P15413877430215315642

`A102781(n+1)+A055670(n+1)`
-/

namespace A162939.P15413877430215315642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 1) + A055670 (n + 1)

end

end A162939.P15413877430215315642

namespace A162939

/-- `A102781(n+1)+A055670(n+1)` -/
def P15413877430215315642.Spec : Prop :=
  ∀ n, P15413877430215315642.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P17386504354903516369

`A036690(n+1)%A072055(n+1)`
-/

namespace A162939.P17386504354903516369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036690 (n + 1)) (A072055 (n + 1))

end

end A162939.P17386504354903516369

namespace A162939

/-- `A036690(n+1)%A072055(n+1)` -/
def P17386504354903516369.Spec : Prop :=
  ∀ n, P17386504354903516369.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P11013351789287394718

`A172190(n+1)%A072055(n+1)`
-/

namespace A162939.P11013351789287394718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A172190 (n + 1)) (A072055 (n + 1))

end

end A162939.P11013351789287394718

namespace A162939

/-- `A172190(n+1)%A072055(n+1)` -/
def P11013351789287394718.Spec : Prop :=
  ∀ n, P11013351789287394718.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P10113503134689893746

`A306190(n+1)%A072055(n+1)`
-/

namespace A162939.P10113503134689893746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306190 (n + 1)) (A072055 (n + 1))

end

end A162939.P10113503134689893746

namespace A162939

/-- `A306190(n+1)%A072055(n+1)` -/
def P10113503134689893746.Spec : Prop :=
  ∀ n, P10113503134689893746.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P17280104939348402266

`eq[1, floor((n+1)/A006530(2*n+1))]+1`
-/

namespace A162939.P17280104939348402266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / (A006530 (2 * n + 1) : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162939.P17280104939348402266

namespace A162939

/-- `eq[1, floor((n+1)/A006530(2*n+1))]+1` -/
def P17280104939348402266.Spec : Prop :=
  ∀ n, (P17280104939348402266.a n : ℤ) = A162939 (n + 1)

end A162939

/-! ## A162939.P10072373504847523418

`record[∑{p}[2*n+1, #]+1+n]`
-/

namespace A162939.P10072373504847523418
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p + 1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P10072373504847523418

namespace A162939

/-- `record[∑{p}[2*n+1, #]+1+n]` -/
def P10072373504847523418.Spec : Prop :=
  ∀ n, (P10072373504847523418.a n : ℤ) = A162939 (n + 1)

end A162939

/-! ## A162939.P10904651312662973847

`record[∑{p}[n+1+n, #]+n+1]`
-/

namespace A162939.P10904651312662973847
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P10904651312662973847

namespace A162939

/-- `record[∑{p}[n+1+n, #]+n+1]` -/
def P10904651312662973847.Spec : Prop :=
  ∀ n, (P10904651312662973847.a n : ℤ) = A162939 (n + 1)

end A162939

/-! ## A162939.P5263059734426489869

`record[n+2-∏{p}[2*n+1, 1-#]]`
-/

namespace A162939.P5263059734426489869
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ∏ p ∈ Nat.primeFactors (f2 n), (1 - (p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162939.P5263059734426489869

namespace A162939

/-- `record[n+2-∏{p}[2*n+1, 1-#]]` -/
def P5263059734426489869.Spec : Prop :=
  ∀ n, P5263059734426489869.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P10899840932966318001

`A026143(A006005(n+1))`
-/

namespace A162939.P10899840932966318001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026143 (A006005 (n + 1)).toNat

end

end A162939.P10899840932966318001

namespace A162939

/-- `A026143(A006005(n+1))` -/
def P10899840932966318001.Spec : Prop :=
  ∀ n, P10899840932966318001.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P8415250395635461518

`A001651(A055670(n+1))`
-/

namespace A162939.P8415250395635461518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A055670 (n + 1)).toNat

end

end A162939.P8415250395635461518

namespace A162939

/-- `A001651(A055670(n+1))` -/
def P8415250395635461518.Spec : Prop :=
  ∀ n, P8415250395635461518.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P1642943196070837100

`A166517(A006093(n+1))`
-/

namespace A162939.P1642943196070837100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 (A006093 (n + 1)).toNat

end

end A162939.P1642943196070837100

namespace A162939

/-- `A166517(A006093(n+1))` -/
def P1642943196070837100.Spec : Prop :=
  ∀ n, P1642943196070837100.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P13180481409100016230

`A286015(A075643(n+2))`
-/

namespace A162939.P13180481409100016230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286015 (A075643 (n + 2)).toNat

end

end A162939.P13180481409100016230

namespace A162939

/-- `A286015(A075643(n+2))` -/
def P13180481409100016230.Spec : Prop :=
  ∀ n, P13180481409100016230.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P1184635022880147838

`A134172(A072055(n+1))`
-/

namespace A162939.P1184635022880147838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134172 (A072055 (n + 1)).toNat

end

end A162939.P1184635022880147838

namespace A162939

/-- `A134172(A072055(n+1))` -/
def P1184635022880147838.Spec : Prop :=
  ∀ n, P1184635022880147838.a n = A162939 (n + 1)

end A162939

/-! ## A162939.P1346545684574754307

`A131739(A100484(n+1))`
-/

namespace A162939.P1346545684574754307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131739 (A100484 (n + 1)).toNat

end

end A162939.P1346545684574754307

namespace A162939

/-- `A131739(A100484(n+1))` -/
def P1346545684574754307.Spec : Prop :=
  ∀ n, P1346545684574754307.a n = A162939 (n + 1)

end A162939

/-!
# A162940: a(n) = binomial(n+1,2)*6^2.

The programs for A162940, the canonical program `A162940.P6076576400821307123` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162940 has offset 0).

The definition of A162940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+1, 2)*6²` (program `A162940.P6076576400821307123`, by `A162940.P6076576400821307123.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A162940.P15134456665903360767

`18*n*(n+1)`
-/

namespace A162940.P15134456665903360767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * n * (n + 1)

end

end A162940.P15134456665903360767

namespace A162940

/-- `18*n*(n+1)` -/
def P15134456665903360767.Spec : Prop :=
  ∀ n, (P15134456665903360767.a n : ℤ) = A162940 n

/-- Found by the tactic `unfold_references`. -/
theorem P15134456665903360767.correct : P15134456665903360767.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P15134456665903360767.a, A162940.P6076576400821307123.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162940

/-! ## A162940.P6076576400821307123

`C(n+1, 2)*6²`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162940

/-- `C(n+1, 2)*6²` -/
def P6076576400821307123.Spec : Prop :=
  ∀ n, (P6076576400821307123.a n : ℤ) = A162940 n

theorem P6076576400821307123.correct : P6076576400821307123.Spec := by
  intro n
  simp only [A162940]

end A162940

/-! ## A162940.P12618873977384921056

`ogf(36x/(1-3x+3x^2-x^3))`
-/

namespace A162940.P12618873977384921056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 36] [1, -3, 3, -1] n

end

end A162940.P12618873977384921056

namespace A162940

/-- `ogf(36x/(1-3x+3x^2-x^3))` -/
def P12618873977384921056.Spec : Prop :=
  ∀ n, P12618873977384921056.a n = A162940 n

/-- Found by the tactic `generating_function`. -/
theorem P12618873977384921056.correct : P12618873977384921056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162940, Nat.add_sub_cancel, A162940.P12618873977384921056.a, A162940.P6076576400821307123.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A162940

/-! ## A162940.P6788198858294257094

`∑[lcm(2, 36*n)]`
-/

namespace A162940.P6788198858294257094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (36 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162940.P6788198858294257094

namespace A162940

/-- `∑[lcm(2, 36*n)]` -/
def P6788198858294257094.Spec : Prop :=
  ∀ n, (P6788198858294257094.a n : ℤ) = A162940 n

end A162940

/-! ## A162940.P12407352672222098615

`36*∑[gcd(n, n)]`
-/

namespace A162940.P12407352672222098615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A162940.P12407352672222098615

namespace A162940

/-- `36*∑[gcd(n, n)]` -/
def P12407352672222098615.Spec : Prop :=
  ∀ n, (P12407352672222098615.a n : ℤ) = A162940 n

end A162940

/-! ## A162940.P10948896078893638595

`and(∑[36*n], -4)`
-/

namespace A162940.P10948896078893638595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-4)

end

end A162940.P10948896078893638595

namespace A162940

/-- `and(∑[36*n], -4)` -/
def P10948896078893638595.Spec : Prop :=
  ∀ n, P10948896078893638595.a n = A162940 n

end A162940

/-! ## A162940.P4862822805175205961

`36*C(n+1, 2)`
-/

namespace A162940.P4862822805175205961
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * Nat.choose (n + 1) 2

end

end A162940.P4862822805175205961

namespace A162940

/-- `36*C(n+1, 2)` -/
def P4862822805175205961.Spec : Prop :=
  ∀ n, (P4862822805175205961.a n : ℤ) = A162940 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4862822805175205961.correct : P4862822805175205961.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P4862822805175205961.a, A162940.P6076576400821307123.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162940

/-! ## A162940.P17111795803192592913

`lcm(6, Δ[n^3])-6`
-/

namespace A162940.P17111795803192592913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 6 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) - 6

end

end A162940.P17111795803192592913

namespace A162940

/-- `lcm(6, Δ[n^3])-6` -/
def P17111795803192592913.Spec : Prop :=
  ∀ n, P17111795803192592913.a n = A162940 n

end A162940

/-! ## A162940.P15836589881720607306

`∑[a(n-1)+36]` with `a(0)=0`
-/

namespace A162940.P15836589881720607306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 36

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162940.P15836589881720607306

namespace A162940

/-- `∑[a(n-1)+36]` -/
def P15836589881720607306.Spec : Prop :=
  ∀ n, (P15836589881720607306.a n : ℤ) = A162940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15836589881720607306.correct : P15836589881720607306.Spec := by
  sequence_tactic Tactics.keepers_merged [A162940] [A162940.P15836589881720607306.f1, A162940.P15836589881720607306.a, A162940.P6076576400821307123.a] []

end A162940

/-! ## A162940.P1974060364691278125

`(6*n)²-a(n-1)` with `a(0)=0`
-/

namespace A162940.P1974060364691278125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((6 * n) ^ 2 : ℤ) - a (n - 1)

end

end A162940.P1974060364691278125

namespace A162940

/-- `(6*n)²-a(n-1)` -/
def P1974060364691278125.Spec : Prop :=
  ∀ n, P1974060364691278125.a n = A162940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1974060364691278125.correct : P1974060364691278125.Spec := by
  sequence_tactic Tactics.keepers_merged [A162940] [A162940.P1974060364691278125.a, A162940.P6076576400821307123.a] []

end A162940

/-! ## A162940.P5992399598652603024

`37*n-(n-a(n-1))` with `a(0)=0`
-/

namespace A162940.P5992399598652603024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (37 * n : ℤ) - ((n : ℤ) - a (n - 1))

end

end A162940.P5992399598652603024

namespace A162940

/-- `37*n-(n-a(n-1))` -/
def P5992399598652603024.Spec : Prop :=
  ∀ n, P5992399598652603024.a n = A162940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5992399598652603024.correct : P5992399598652603024.Spec := by
  sequence_tactic Tactics.keepers_merged [A162940] [A162940.P5992399598652603024.a, A162940.P6076576400821307123.a] []

end A162940

/-! ## A162940.P15314984852747632926

`a(n-1)+n/(1/6)²` with `a(0)=0`
-/

namespace A162940.P15314984852747632926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n : ℚ) / ((1 : ℚ) / 6) ^ 2

end

end A162940.P15314984852747632926

namespace A162940

/-- `a(n-1)+n/(1/6)²` -/
def P15314984852747632926.Spec : Prop :=
  ∀ n, P15314984852747632926.a n = (A162940 n : ℚ)

end A162940

/-! ## A162940.P4816356492989362048

`∑[A044102(n)]`
-/

namespace A162940.P4816356492989362048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044102 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162940.P4816356492989362048

namespace A162940

/-- `∑[A044102(n)]` -/
def P4816356492989362048.Spec : Prop :=
  ∀ n, P4816356492989362048.a n = A162940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4816356492989362048.correct : P4816356492989362048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162940] [A162940.P4816356492989362048.f1, A162940.P4816356492989362048.a, A162940.P6076576400821307123.a] [A044102, A044102.P13317920450440868156.a]

end A162940

/-! ## A162940.P18176150850459929750

`A164016(n)-6`
-/

namespace A162940.P18176150850459929750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164016 n - 6

end

end A162940.P18176150850459929750

namespace A162940

/-- `A164016(n)-6` -/
def P18176150850459929750.Spec : Prop :=
  ∀ n, P18176150850459929750.a n = A162940 n

/-- Found by the tactic `unfold_references`. -/
theorem P18176150850459929750.correct : P18176150850459929750.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P18176150850459929750.a, A162940.P6076576400821307123.a, A164016, A164016.P9958735219434589405.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162940

/-! ## A162940.P3418540892176687168

`∑[A085959(n)-n]`
-/

namespace A162940.P3418540892176687168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085959 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162940.P3418540892176687168

namespace A162940

/-- `∑[A085959(n)-n]` -/
def P3418540892176687168.Spec : Prop :=
  ∀ n, P3418540892176687168.a n = A162940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3418540892176687168.correct : P3418540892176687168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162940] [A162940.P3418540892176687168.f1, A162940.P3418540892176687168.a, A162940.P6076576400821307123.a] [A085959, A085959.P3841702424596331541.a]

end A162940

/-! ## A162940.P4997647248330282185

`∑[n*A040306(n)]`
-/

namespace A162940.P4997647248330282185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A040306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162940.P4997647248330282185

namespace A162940

/-- `∑[n*A040306(n)]` -/
def P4997647248330282185.Spec : Prop :=
  ∀ n, P4997647248330282185.a n = A162940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4997647248330282185.correct : P4997647248330282185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162940] [A162940.P4997647248330282185.f1, A162940.P4997647248330282185.a, A162940.P6076576400821307123.a] [A040306, A040306.P14326971931633997586.a]

end A162940

/-! ## A162940.P13700677753421620198

`A195316(n+1)-1`
-/

namespace A162940.P13700677753421620198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195316 (n + 1) - 1

end

end A162940.P13700677753421620198

namespace A162940

/-- `A195316(n+1)-1` -/
def P13700677753421620198.Spec : Prop :=
  ∀ n, P13700677753421620198.a n = A162940 n

/-- Found by the tactic `unfold_references`. -/
theorem P13700677753421620198.correct : P13700677753421620198.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P13700677753421620198.a, A162940.P6076576400821307123.a, A195316, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162940

/-! ## A162940.P12087724464057326166

`2*A001504(n)-4`
-/

namespace A162940.P12087724464057326166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001504 n - 4

end

end A162940.P12087724464057326166

namespace A162940

/-- `2*A001504(n)-4` -/
def P12087724464057326166.Spec : Prop :=
  ∀ n, P12087724464057326166.a n = A162940 n

/-- Found by the tactic `unfold_references`. -/
theorem P12087724464057326166.correct : P12087724464057326166.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P12087724464057326166.a, A162940.P6076576400821307123.a, A001504, A001504.P13639601878872911563.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162940

/-! ## A162940.P14727244749333545023

`A144410(n)/2-4`
-/

namespace A162940.P14727244749333545023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144410 n : ℚ) / 2 - 4

end

end A162940.P14727244749333545023

namespace A162940

/-- `A144410(n)/2-4` -/
def P14727244749333545023.Spec : Prop :=
  ∀ n, P14727244749333545023.a n = (A162940 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14727244749333545023.correct : P14727244749333545023.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P14727244749333545023.a, A162940.P6076576400821307123.a, A144410, A144410.P8365255097243004447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162940

/-! ## A162940.P3663950236898211995

`(A001513(n)-5)/2`
-/

namespace A162940.P3663950236898211995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001513 n - 5 : ℚ) / 2

end

end A162940.P3663950236898211995

namespace A162940

/-- `(A001513(n)-5)/2` -/
def P3663950236898211995.Spec : Prop :=
  ∀ n, P3663950236898211995.a n = (A162940 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3663950236898211995.correct : P3663950236898211995.Spec := by
  intro n
  simp only [A162940, Nat.add_sub_cancel, A162940.P3663950236898211995.a, A162940.P6076576400821307123.a, A001513, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162940

/-!
# A162941: Number of reduced words of length n in Coxeter group on 7 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162941, there is no canonical definition to state claims against.
-/

/-! ## A162941.P14922856685109439779

`A156253(A289799(n))`
-/

namespace A162941.P14922856685109439779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156253 (A289799 n).toNat

end

end A162941.P14922856685109439779

/-!
# A162942: a(n) = binomial(n+1,2)*7^2.

The programs for A162942, the canonical program `A162942.P11600580126520269022` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162942 has offset 0).

The definition of A162942 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+1, 2)*7²` (program `A162942.P11600580126520269022`, by `A162942.P11600580126520269022.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A162942.P8326097929889694124

`49*C(n+1, 2)`
-/

namespace A162942.P8326097929889694124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  49 * Nat.choose (n + 1) 2

end

end A162942.P8326097929889694124

namespace A162942

/-- `49*C(n+1, 2)` -/
def P8326097929889694124.Spec : Prop :=
  ∀ n, (P8326097929889694124.a n : ℤ) = A162942 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8326097929889694124.correct : P8326097929889694124.Spec := by
  intro n
  simp only [A162942, Nat.add_sub_cancel, A162942.P8326097929889694124.a, A162942.P11600580126520269022.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162942

/-! ## A162942.P11600580126520269022

`C(n+1, 2)*7²`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162942

/-- `C(n+1, 2)*7²` -/
def P11600580126520269022.Spec : Prop :=
  ∀ n, (P11600580126520269022.a n : ℤ) = A162942 n

theorem P11600580126520269022.correct : P11600580126520269022.Spec := by
  intro n
  simp only [A162942]

end A162942

/-! ## A162942.P10120529537846320901

`ogf(49x/(1-3x+3x^2-x^3))`
-/

namespace A162942.P10120529537846320901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 49] [1, -3, 3, -1] n

end

end A162942.P10120529537846320901

namespace A162942

/-- `ogf(49x/(1-3x+3x^2-x^3))` -/
def P10120529537846320901.Spec : Prop :=
  ∀ n, P10120529537846320901.a n = A162942 n

/-- Found by the tactic `generating_function`. -/
theorem P10120529537846320901.correct : P10120529537846320901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162942, Nat.add_sub_cancel, A162942.P10120529537846320901.a, A162942.P11600580126520269022.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A162942

/-! ## A162942.P7044815982013660926

`49*n*(n+1)/2`
-/

namespace A162942.P7044815982013660926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (49 * n * (n + 1) : ℚ) / 2

end

end A162942.P7044815982013660926

namespace A162942

/-- `49*n*(n+1)/2` -/
def P7044815982013660926.Spec : Prop :=
  ∀ n, P7044815982013660926.a n = (A162942 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7044815982013660926.correct : P7044815982013660926.Spec := by
  intro n
  simp only [A162942, Nat.add_sub_cancel, A162942.P7044815982013660926.a, A162942.P11600580126520269022.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162942

/-! ## A162942.P8921040681043226688

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=49, a(2)=147`
-/

namespace A162942.P8921040681043226688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 49, 147] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A162942.P8921040681043226688

namespace A162942

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P8921040681043226688.Spec : Prop :=
  ∀ n, P8921040681043226688.a n = A162942 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8921040681043226688.correct : P8921040681043226688.Spec := by
  sequence_tactic Tactics.keepers_merged [A162942] [A162942.P8921040681043226688.a, A162942.P11600580126520269022.a] []

end A162942

/-! ## A162942.P6618296364527459659

`49*A000217(n)`
-/

namespace A162942.P6618296364527459659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  49 * A000217 n

end

end A162942.P6618296364527459659

namespace A162942

/-- `49*A000217(n)` -/
def P6618296364527459659.Spec : Prop :=
  ∀ n, P6618296364527459659.a n = A162942 n

/-- Found by the tactic `unfold_references`. -/
theorem P6618296364527459659.correct : P6618296364527459659.Spec := by
  intro n
  simp only [A162942, Nat.add_sub_cancel, A162942.P6618296364527459659.a, A162942.P11600580126520269022.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162942

/-! ## A162942.P2133155935175109104

`∑[a(n-1)+49]` with `a(0)=0`
-/

namespace A162942.P2133155935175109104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 49

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162942.P2133155935175109104

namespace A162942

/-- `∑[a(n-1)+49]` -/
def P2133155935175109104.Spec : Prop :=
  ∀ n, (P2133155935175109104.a n : ℤ) = A162942 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2133155935175109104.correct : P2133155935175109104.Spec := by
  sequence_tactic Tactics.keepers_merged [A162942] [A162942.P2133155935175109104.f1, A162942.P2133155935175109104.a, A162942.P11600580126520269022.a] []

end A162942

/-! ## A162942.P6620006506945226066

`a(n-1)+49*n` with `a(0)=0`
-/

namespace A162942.P6620006506945226066
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 49 * n

end

end A162942.P6620006506945226066

namespace A162942

/-- `a(n-1)+49*n` -/
def P6620006506945226066.Spec : Prop :=
  ∀ n, (P6620006506945226066.a n : ℤ) = A162942 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6620006506945226066.correct : P6620006506945226066.Spec := by
  sequence_tactic Tactics.keepers_merged [A162942] [A162942.P6620006506945226066.a, A162942.P11600580126520269022.a] []

end A162942

/-! ## A162942.P13766568657684152156

`(7*n)²-a(n-1)` with `a(0)=0`
-/

namespace A162942.P13766568657684152156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((7 * n) ^ 2 : ℤ) - a (n - 1)

end

end A162942.P13766568657684152156

namespace A162942

/-- `(7*n)²-a(n-1)` -/
def P13766568657684152156.Spec : Prop :=
  ∀ n, P13766568657684152156.a n = A162942 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13766568657684152156.correct : P13766568657684152156.Spec := by
  sequence_tactic Tactics.keepers_merged [A162942] [A162942.P13766568657684152156.a, A162942.P11600580126520269022.a] []

end A162942

/-! ## A162942.P14036601670128765519

`50*n-(n-a(n-1))` with `a(0)=0`
-/

namespace A162942.P14036601670128765519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (50 * n : ℤ) - ((n : ℤ) - a (n - 1))

end

end A162942.P14036601670128765519

namespace A162942

/-- `50*n-(n-a(n-1))` -/
def P14036601670128765519.Spec : Prop :=
  ∀ n, P14036601670128765519.a n = A162942 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14036601670128765519.correct : P14036601670128765519.Spec := by
  sequence_tactic Tactics.keepers_merged [A162942] [A162942.P14036601670128765519.a, A162942.P11600580126520269022.a] []

end A162942

/-! ## A162942.P5056523637466727197

`A061792(n)-6`
-/

namespace A162942.P5056523637466727197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061792 n - 6

end

end A162942.P5056523637466727197

namespace A162942

/-- `A061792(n)-6` -/
def P5056523637466727197.Spec : Prop :=
  ∀ n, P5056523637466727197.a n = A162942 n

end A162942

/-! ## A162942.P15485683165299220445

`7*A024966(n)`
-/

namespace A162942.P15485683165299220445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A024966 n

end

end A162942.P15485683165299220445

namespace A162942

/-- `7*A024966(n)` -/
def P15485683165299220445.Spec : Prop :=
  ∀ n, P15485683165299220445.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15485683165299220445.correct : P15485683165299220445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P15485683165299220445.a, A162942.P11600580126520269022.a] [A024966, A024966.P13655130601022367739.a]

end A162942

/-! ## A162942.P17777220453500398876

`A001526(n)/2-3`
-/

namespace A162942.P17777220453500398876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001526 n : ℚ) / 2 - 3

end

end A162942.P17777220453500398876

namespace A162942

/-- `A001526(n)/2-3` -/
def P17777220453500398876.Spec : Prop :=
  ∀ n, P17777220453500398876.a n = (A162942 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17777220453500398876.correct : P17777220453500398876.Spec := by
  intro n
  simp only [A162942, Nat.add_sub_cancel, A162942.P17777220453500398876.a, A162942.P11600580126520269022.a, A001526, A001526.P12617765537680755072.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162942

/-! ## A162942.P11683260957372566410

`A177060(n)/2-5`
-/

namespace A162942.P11683260957372566410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A177060 n : ℚ) / 2 - 5

end

end A162942.P11683260957372566410

namespace A162942

/-- `A177060(n)/2-5` -/
def P11683260957372566410.Spec : Prop :=
  ∀ n, P11683260957372566410.a n = (A162942 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11683260957372566410.correct : P11683260957372566410.Spec := by
  intro n
  simp only [A162942, Nat.add_sub_cancel, A162942.P11683260957372566410.a, A162942.P11600580126520269022.a, A177060, A177060.P646170667136550175.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A162942

/-! ## A162942.P14388189637580550549

`A114444(n)+A051871(n)`
-/

namespace A162942.P14388189637580550549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114444 n + A051871 n

end

end A162942.P14388189637580550549

namespace A162942

/-- `A114444(n)+A051871(n)` -/
def P14388189637580550549.Spec : Prop :=
  ∀ n, P14388189637580550549.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14388189637580550549.correct : P14388189637580550549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P14388189637580550549.a, A162942.P11600580126520269022.a] [A051871, A051871.P17734771156437103142.a, A114444, A114444.P13670265799180391886.a]

end A162942

/-! ## A162942.P7130458112445116173

`A195038(n)+A033996(n)`
-/

namespace A162942.P7130458112445116173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195038 n + A033996 n

end

end A162942.P7130458112445116173

namespace A162942

/-- `A195038(n)+A033996(n)` -/
def P7130458112445116173.Spec : Prop :=
  ∀ n, P7130458112445116173.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7130458112445116173.correct : P7130458112445116173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P7130458112445116173.a, A162942.P11600580126520269022.a] [A033996, A033996.P3972738276246908348.a, A195038, A195038.P3509519855277570729.a]

end A162942

/-! ## A162942.P1364149647660891980

`A162940(n)+A152741(n)`
-/

namespace A162942.P1364149647660891980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162940 n + A152741 n

end

end A162942.P1364149647660891980

namespace A162942

/-- `A162940(n)+A152741(n)` -/
def P1364149647660891980.Spec : Prop :=
  ∀ n, P1364149647660891980.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1364149647660891980.correct : P1364149647660891980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P1364149647660891980.a, A162942.P11600580126520269022.a] [A152741, A152741.P7980858268798399893.a, A162940, A162940.P6076576400821307123.a]

end A162942

/-! ## A162942.P14173371369052436232

`A173309(n)+A152740(n)`
-/

namespace A162942.P14173371369052436232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173309 n + A152740 n

end

end A162942.P14173371369052436232

namespace A162942

/-- `A173309(n)+A152740(n)` -/
def P14173371369052436232.Spec : Prop :=
  ∀ n, P14173371369052436232.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14173371369052436232.correct : P14173371369052436232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P14173371369052436232.a, A162942.P11600580126520269022.a] [A152740, A152740.P17073623935816506137.a, A173309, A173309.P14730977432803289593.a]

end A162942

/-! ## A162942.P15681556343789699808

`A194715(n)+A173308(n)`
-/

namespace A162942.P15681556343789699808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194715 n + A173308 n

end

end A162942.P15681556343789699808

namespace A162942

/-- `A194715(n)+A173308(n)` -/
def P15681556343789699808.Spec : Prop :=
  ∀ n, P15681556343789699808.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15681556343789699808.correct : P15681556343789699808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P15681556343789699808.a, A162942.P11600580126520269022.a] [A173308, A173308.P4817436796078873519.a, A194715, A194715.P15023860286483774250.a]

end A162942

/-! ## A162942.P11944082675438769080

`A195039(n)+A173307(n)`
-/

namespace A162942.P11944082675438769080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195039 n + A173307 n

end

end A162942.P11944082675438769080

namespace A162942

/-- `A195039(n)+A173307(n)` -/
def P11944082675438769080.Spec : Prop :=
  ∀ n, P11944082675438769080.a n = A162942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11944082675438769080.correct : P11944082675438769080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162942] [A162942.P11944082675438769080.a, A162942.P11600580126520269022.a] [A173307, A173307.P1544508757824544434.a, A195039, A195039.P10328858079798862408.a]

end A162942

/-!
# A162943: a(n) = 2^(1-A002321(n)).

The programs for A162943, the canonical program `A162943.P491532916148086693` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162943 has offset 1).

The definition of A162943 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162943.P491532916148086693

`floor(2^∑[round(-(∏{p}[n+1, -#]/(n+3)))])`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162943

/-- `floor(2^∑[round(-(∏{p}[n+1, -#]/(n+3)))])` -/
def P491532916148086693.Spec : Prop :=
  ∀ n, P491532916148086693.a n = A162943 (n + 1)

theorem P491532916148086693.correct : P491532916148086693.Spec := by
  intro n
  simp only [A162943, Nat.add_sub_cancel]

end A162943

/-! ## A162943.P18344312522211692180

`floor(2^∑[A157658(1+n)])`
-/

namespace A162943.P18344312522211692180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157658 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)⌋

end

end A162943.P18344312522211692180

namespace A162943

/-- `floor(2^∑[A157658(1+n)])` -/
def P18344312522211692180.Spec : Prop :=
  ∀ n, P18344312522211692180.a n = A162943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18344312522211692180.correct : P18344312522211692180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162943] [A162943.P18344312522211692180.f1, A162943.P18344312522211692180.a, A162943.P491532916148086693.f2, A162943.P491532916148086693.f1, A162943.P491532916148086693.a] [A157658, A157658.P9261385800012601708.f1, A157658.P9261385800012601708.a]

end A162943

/-! ## A162943.P8132801971640335665

`floor(2^(1-A002321(n+1)))`
-/

namespace A162943.P8132801971640335665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (1 - A002321 (n + 1) : ℤ)⌋

end

end A162943.P8132801971640335665

namespace A162943

/-- `floor(2^(1-A002321(n+1)))` -/
def P8132801971640335665.Spec : Prop :=
  ∀ n, P8132801971640335665.a n = A162943 (n + 1)

end A162943

/-! ## A162943.P15487348431901257435

`floor(2/2^∑[A008683(n+1)])`
-/

namespace A162943.P15487348431901257435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)⌋

end

end A162943.P15487348431901257435

namespace A162943

/-- `floor(2/2^∑[A008683(n+1)])` -/
def P15487348431901257435.Spec : Prop :=
  ∀ n, P15487348431901257435.a n = A162943 (n + 1)

end A162943

/-! ## A162943.P14224034532508775056

`A162944(∑[n]+1)`
-/

namespace A162943.P14224034532508775056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162944 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A162943.P14224034532508775056

namespace A162943

/-- `A162944(∑[n]+1)` -/
def P14224034532508775056.Spec : Prop :=
  ∀ n, P14224034532508775056.a n = A162943 (n + 1)

end A162943

/-! ## A162943.P16131342637456183016

`floor(2^-A100198(n+1))`
-/

namespace A162943.P16131342637456183016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (-A100198 (n + 1) : ℤ)⌋

end

end A162943.P16131342637456183016

namespace A162943

/-- `floor(2^-A100198(n+1))` -/
def P16131342637456183016.Spec : Prop :=
  ∀ n, P16131342637456183016.a n = A162943 (n + 1)

end A162943

/-! ## A162943.P1626805522778919779

`A131577(2-∑[A307445((n+1)²)])`
-/

namespace A162943.P1626805522778919779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307445 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (2 - ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A162943.P1626805522778919779

namespace A162943

/-- `A131577(2-∑[A307445((n+1)²)])` -/
def P1626805522778919779.Spec : Prop :=
  ∀ n, P1626805522778919779.a n = A162943 (n + 1)

end A162943

/-! ## A162943.P8198828107789424994

`2^∑[A157658(A242419(n+1))]`
-/

namespace A162943.P8198828107789424994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157658 (A242419 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A162943.P8198828107789424994

namespace A162943

/-- `2^∑[A157658(A242419(n+1))]` -/
def P8198828107789424994.Spec : Prop :=
  ∀ n, P8198828107789424994.a n = (A162943 (n + 1) : ℚ)

end A162943

/-!
# A162944: A162943(A010766).

The programs for A162944, the canonical program `A162944.P8521714573655966395` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162944 has offset 1).

The definition of A162944 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162944.P8521714573655966395

`A162943(A010766(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162944

/-- `A162943(A010766(n+1))` -/
def P8521714573655966395.Spec : Prop :=
  ∀ n, P8521714573655966395.a n = A162944 (n + 1)

theorem P8521714573655966395.correct : P8521714573655966395.Spec := by
  intro n
  simp only [A162944, Nat.add_sub_cancel]

end A162944

/-!
# A162947: Numbers k such that the product of all divisors of k equals k^3.

The programs for A162947, the canonical program `A162947.P2383251509124428934` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162947 has offset 1).

The definition of A162947 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162947.P2383251509124428934

`eq[7, C(7, A000005(n+1))]+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A162947

/-- `eq[7, C(7, A000005(n+1))]+1` -/
def P2383251509124428934.Spec : Prop :=
  ∀ n, (P2383251509124428934.a n : ℤ) = A162947 (n + 1)

theorem P2383251509124428934.correct : P2383251509124428934.Spec := by
  intro n
  simp only [A162947, Nat.add_sub_cancel]

end A162947

/-! ## A162947.P8941574440776874184

`∪[A030515(1+n), A016757(n)]`
-/

namespace A162947.P8941574440776874184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016757 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P8941574440776874184

namespace A162947

/-- `∪[A030515(1+n), A016757(n)]` -/
def P8941574440776874184.Spec : Prop :=
  ∀ n, (P8941574440776874184.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P10438736545557934982

`∪[A016761(n), A030515(n+1)]`
-/

namespace A162947.P10438736545557934982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016761 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P10438736545557934982

namespace A162947

/-- `∪[A016761(n), A030515(n+1)]` -/
def P10438736545557934982.Spec : Prop :=
  ∀ n, (P10438736545557934982.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P14867398971751963045

`∪[A030515(n+1), A016783(n)]`
-/

namespace A162947.P14867398971751963045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016783 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P14867398971751963045

namespace A162947

/-- `∪[A030515(n+1), A016783(n)]` -/
def P14867398971751963045.Spec : Prop :=
  ∀ n, (P14867398971751963045.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P8973912391385398555

`∪[A016784(n), A030515(n+1)]`
-/

namespace A162947.P8973912391385398555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016784 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P8973912391385398555

namespace A162947

/-- `∪[A016784(n), A030515(n+1)]` -/
def P8973912391385398555.Spec : Prop :=
  ∀ n, (P8973912391385398555.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P9573802828067345085

`∪[A030515(n+1), A016817(n)]`
-/

namespace A162947.P9573802828067345085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016817 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P9573802828067345085

namespace A162947

/-- `∪[A030515(n+1), A016817(n)]` -/
def P9573802828067345085.Spec : Prop :=
  ∀ n, (P9573802828067345085.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P10544454645068992708

`∪[A030515(n+1), A016818(n)]`
-/

namespace A162947.P10544454645068992708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016818 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P10544454645068992708

namespace A162947

/-- `∪[A030515(n+1), A016818(n)]` -/
def P10544454645068992708.Spec : Prop :=
  ∀ n, (P10544454645068992708.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P3653512716212125483

`∪[A030515(n+1), A017177(n)]`
-/

namespace A162947.P3653512716212125483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017177 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P3653512716212125483

namespace A162947

/-- `∪[A030515(n+1), A017177(n)]` -/
def P3653512716212125483.Spec : Prop :=
  ∀ n, (P3653512716212125483.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P17889333360590025898

`∪[A030515(n+1), A017284(n)]`
-/

namespace A162947.P17889333360590025898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017284 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P17889333360590025898

namespace A162947

/-- `∪[A030515(n+1), A017284(n)]` -/
def P17889333360590025898.Spec : Prop :=
  ∀ n, (P17889333360590025898.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P13091452272505181890

`∪[A030515(n+1), A017285(n)]`
-/

namespace A162947.P13091452272505181890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017285 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162947.P13091452272505181890

namespace A162947

/-- `∪[A030515(n+1), A017285(n)]` -/
def P13091452272505181890.Spec : Prop :=
  ∀ n, (P13091452272505181890.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P18060628972428076106

`record[(n+1)/A282937(A000005(n+1)-1)]`
-/

namespace A162947.P18060628972428076106
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A282937 (A000005 (n + 1) - 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162947.P18060628972428076106

namespace A162947

/-- `record[(n+1)/A282937(A000005(n+1)-1)]` -/
def P18060628972428076106.Spec : Prop :=
  ∀ n, P18060628972428076106.a n = (A162947 (n + 1) : ℚ)

end A162947

/-! ## A162947.P854106195303490216

`record[(n+1)/A347594(2*A000005(n+1))]`
-/

namespace A162947.P854106195303490216
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A347594 (2 * A000005 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162947.P854106195303490216

namespace A162947

/-- `record[(n+1)/A347594(2*A000005(n+1))]` -/
def P854106195303490216.Spec : Prop :=
  ∀ n, P854106195303490216.a n = (A162947 (n + 1) : ℚ)

end A162947

/-! ## A162947.P1678293863241199136

`eq[2, A089555((A000005(n+1)-1)²+1)]+1`
-/

namespace A162947.P1678293863241199136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089555 ((A000005 (n + 1) - 1) ^ 2 + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162947.P1678293863241199136

namespace A162947

/-- `eq[2, A089555((A000005(n+1)-1)²+1)]+1` -/
def P1678293863241199136.Spec : Prop :=
  ∀ n, (P1678293863241199136.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P10433807326921059598

`lt[A318884(C(A000005(n+1)+3, 2))², 14]+1`
-/

namespace A162947.P10433807326921059598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318884 (Nat.choose (A000005 (n + 1) + 3).toNat 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A162947.P10433807326921059598

namespace A162947

/-- `lt[A318884(C(A000005(n+1)+3, 2))², 14]+1` -/
def P10433807326921059598.Spec : Prop :=
  ∀ n, (P10433807326921059598.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P15221112615511341461

`A079427(a(n-1))` with `a(0)=1, a(1)=12`
-/

namespace A162947.P15221112615511341461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  A079427 (a (n - 1)).toNat

end

end A162947.P15221112615511341461

namespace A162947

/-- `A079427(a(n-1))` -/
def P15221112615511341461.Spec : Prop :=
  ∀ n, P15221112615511341461.a n = A162947 (n + 1)

end A162947

/-! ## A162947.P7168206774269293827

`eq[1, A059252(A145154(n)-1)]`
-/

namespace A162947.P7168206774269293827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059252 (A145154 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162947.P7168206774269293827

namespace A162947

/-- `eq[1, A059252(A145154(n)-1)]` -/
def P7168206774269293827.Spec : Prop :=
  ∀ n, (P7168206774269293827.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P16768994576196082827

`eq[A000005(A000005(n+1)), A264440(n+1)]+1`
-/

namespace A162947.P16768994576196082827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264440 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A162947.P16768994576196082827

namespace A162947

/-- `eq[A000005(A000005(n+1)), A264440(n+1)]+1` -/
def P16768994576196082827.Spec : Prop :=
  ∀ n, (P16768994576196082827.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P12964116098715754808

`eq[A000005(n+1), A265894(A032741(n+1))]+1`
-/

namespace A162947.P12964116098715754808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265894 (A032741 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A162947.P12964116098715754808

namespace A162947

/-- `eq[A000005(n+1), A265894(A032741(n+1))]+1` -/
def P12964116098715754808.Spec : Prop :=
  ∀ n, (P12964116098715754808.a n : ℤ) = A162947 (n + 1)

end A162947

/-! ## A162947.P722169684952154447

`eq[(n+1)², A007956(n+1)]+1`
-/

namespace A162947.P722169684952154447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007956 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162947.P722169684952154447

namespace A162947

/-- `eq[(n+1)², A007956(n+1)]+1` -/
def P722169684952154447.Spec : Prop :=
  ∀ n, (P722169684952154447.a n : ℤ) = A162947 (n + 1)

end A162947

/-!
# A162948: Numbers with a sum of digits equal to their smallest prime factor.

The programs for A162948, there is no canonical definition to state claims against.
-/

/-! ## A162948.P2031801156403088433

`eq[A090088(n+1), A169805(n)]`
-/

namespace A162948.P2031801156403088433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162948.P2031801156403088433

/-! ## A162948.P16935966528728198487

`eq[A160942(n+1), A271669(n+1)]`
-/

namespace A162948.P16935966528728198487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271669 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162948.P16935966528728198487

/-! ## A162948.P6569748958138658496

`eq[A020639(A114112(n+1)), A007953(n)]`
-/

namespace A162948.P6569748958138658496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A114112 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162948.P6569748958138658496

/-! ## A162948.P6823705535273779418

`eq[A001057(A160941(n+1)), A175126(n)]`
-/

namespace A162948.P6823705535273779418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A160941 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162948.P6823705535273779418

/-! ## A162948.P4847226395907715749

`eq[A007953(n), A102457(A004442(n+2))]`
-/

namespace A162948.P4847226395907715749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102457 (A004442 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162948.P4847226395907715749

/-!
# A162949: Number of reduced words of length n in Coxeter group on 8 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162949, there is no canonical definition to state claims against.
-/

/-! ## A162949.P10401623091673277220

`A378033(∑[A323559(n+1)])`
-/

namespace A162949.P10401623091673277220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323559 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378033 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A162949.P10401623091673277220

/-!
# A162950: Primes whose square contains no repeated digit.

The programs for A162950, there is no canonical definition to state claims against.
-/

/-! ## A162950.P16393963433423789912

`p?[A119509(n+1)]`
-/

namespace A162950.P16393963433423789912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162950.P16393963433423789912

/-! ## A162950.P5919301352822936082

`p?[record[A119509(A291769(n))]]`
-/

namespace A162950.P5919301352822936082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162950.P5919301352822936082

/-! ## A162950.P8538878651507582955

`record[A006530(A119509(n+2))]`
-/

namespace A162950.P8538878651507582955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A119509 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162950.P8538878651507582955

/-! ## A162950.P16902275015866628260

`filter[A119509(n+1), A010051(#)]`
-/

namespace A162950.P16902275015866628260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A162950.P16902275015866628260

/-! ## A162950.P11822582042305992501

`∩[A000040(n+1), A119509(n+1)]`
-/

namespace A162950.P11822582042305992501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162950.P11822582042305992501

/-! ## A162950.P12283523665488006537

`∩[A049573(n+1), A119509(n+1)]`
-/

namespace A162950.P12283523665488006537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049573 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162950.P12283523665488006537

/-! ## A162950.P17515999201855544717

`∩[A058853(n+1), A119509(n+1)]`
-/

namespace A162950.P17515999201855544717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162950.P17515999201855544717

/-! ## A162950.P4052385027102439929

`∩[A106118(n+1), A119509(n+1)]`
-/

namespace A162950.P4052385027102439929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162950.P4052385027102439929

/-! ## A162950.P16968357924212552847

`∩[A119509(n+1), A182140(n+1)]`
-/

namespace A162950.P16968357924212552847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162950.P16968357924212552847

/-!
# A162952: A positive integer n is included if n and the number of divisors of n contain the same number of 1's in their binary representations.

The programs for A162952, there is no canonical definition to state claims against.
-/

/-! ## A162952.P460625352599163117

`eq[A000120(n), A000120(A145154(n))]`
-/

namespace A162952.P460625352599163117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P460625352599163117

/-! ## A162952.P12848663256489782459

`eq[A001316(n), A001316(A145154(n))]`
-/

namespace A162952.P12848663256489782459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P12848663256489782459

/-! ## A162952.P17989662460909546412

`eq[A038573(n), A038573(A145154(n))]`
-/

namespace A162952.P17989662460909546412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P17989662460909546412

/-! ## A162952.P17878971267867785554

`eq[A048883(n), A048883(A145154(n))]`
-/

namespace A162952.P17878971267867785554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048883 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048883 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P17878971267867785554

/-! ## A162952.P10290355926982707122

`eq[A131762(n), A131762(A145154(n))]`
-/

namespace A162952.P10290355926982707122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131762 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131762 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P10290355926982707122

/-! ## A162952.P14376721674357453427

`eq[A000120(n), A000120(A032741(n)+1)]`
-/

namespace A162952.P14376721674357453427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A032741 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P14376721674357453427

/-! ## A162952.P12846794973256030346

`eq[A001316(n), A001316(A032741(n)+1)]`
-/

namespace A162952.P12846794973256030346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A032741 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P12846794973256030346

/-! ## A162952.P9179440300070216726

`eq[A324467(A032741(n)+1), A324467(n)]`
-/

namespace A162952.P9179440300070216726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324467 (A032741 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324467 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162952.P9179440300070216726

/-!
# A162953: a(n) = the number of divisors of A162952(n).

The programs for A162953, there is no canonical definition to state claims against.
-/

/-! ## A162953.P3689823447693819066

`∏{e}[A162952(1+n), #+1]`
-/

namespace A162953.P3689823447693819066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A162953.P3689823447693819066

/-! ## A162953.P12755329016751393766

`∑{d}[A162952(n+1), A057432(C(2, #))]`
-/

namespace A162953.P12755329016751393766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057432 (Nat.choose 2 d)

end

end A162953.P12755329016751393766

/-! ## A162953.P1441603677097446264

`∑{d}[A162952(n+1), A055642(val(#+1, 9))]`
-/

namespace A162953.P1441603677097446264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A055642 (SequenceMachineLib.valuation (d + 1) 9)

end

end A162953.P1441603677097446264

/-! ## A162953.P3297966931033304019

`∑{d}[A162952(n+1), A256158(val(#+1, 9))]`
-/

namespace A162953.P3297966931033304019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A256158 (SequenceMachineLib.valuation (d + 1) 9)

end

end A162953.P3297966931033304019

/-! ## A162953.P8151938804549472691

`∑{d}[A162952(n+1), gcd(#, A210498(n+1))]`
-/

namespace A162953.P8151938804549472691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.gcd (d : ℤ) (A210498 (n + 1))

end

end A162953.P8151938804549472691

/-! ## A162953.P12475082954281056540

`A000005(A162952(n+1))`
-/

namespace A162953.P12475082954281056540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A162952 (n + 1)).toNat

end

end A162953.P12475082954281056540

/-! ## A162953.P10844740174073547017

`∑{d}[A162952(n+1), A000120(A020639(3*#)-1)]`
-/

namespace A162953.P10844740174073547017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000120 (A020639 (3 * d) - 1).toNat

end

end A162953.P10844740174073547017

/-! ## A162953.P5480660691848841647

`∑{d}[A162952(n+1), A002472(A020639(3*#)-1)]`
-/

namespace A162953.P5480660691848841647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A002472 (A020639 (3 * d) - 1).toNat

end

end A162953.P5480660691848841647

/-! ## A162953.P9538881673467502646

`A320111(2*A162952(n+1))`
-/

namespace A162953.P9538881673467502646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * A162952 (n + 1)).toNat

end

end A162953.P9538881673467502646

/-!
# A162955: a(1)=1. a(n) = the smallest integer >a(n-1) such that both a(n) and the number of divisors of a(n) contain the same number of 1's in their binary representations as n has when written in binary.

The programs for A162955, there is no canonical definition to state claims against.
-/

/-! ## A162955.P2065341857034652906

`A186004(A331236(n+2)+1)`
-/

namespace A162955.P2065341857034652906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186004 (A331236 (n + 2) + 1).toNat

end

end A162955.P2065341857034652906

/-!
# A162956: a(0) = 0, a(1) = 1; a(2^i + j) = 3a(j) + a(j + 1) for 0 <= j < 2^i.

The programs for A162956, there is no canonical definition to state claims against.
-/

/-! ## A162956.P11862458813229362995

`A170863(n)-A170858(n)`
-/

namespace A162956.P11862458813229362995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170863 n - A170858 n

end

end A162956.P11862458813229362995

/-! ## A162956.P15234168767016834179

`A170868(n)-A170863(n)`
-/

namespace A162956.P15234168767016834179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170868 n - A170863 n

end

end A162956.P15234168767016834179

/-! ## A162956.P12635580533815948454

`(A170868(n)-A170858(n))/2`
-/

namespace A162956.P12635580533815948454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A170868 n - A170858 n : ℚ) / 2

end

end A162956.P12635580533815948454

/-! ## A162956.P16383134932120882568

`A014682(A170868(n)-A170858(n))`
-/

namespace A162956.P16383134932120882568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A170868 n - A170858 n).toNat

end

end A162956.P16383134932120882568

/-! ## A162956.P13189353661127491786

`A001281(A170868(n)-A170858(n))`
-/

namespace A162956.P13189353661127491786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A170868 n - A170858 n).toNat

end

end A162956.P13189353661127491786

/-! ## A162956.P14555184900531867306

`A004525(A170868(n)-A170858(n))`
-/

namespace A162956.P14555184900531867306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A170868 n - A170858 n).toNat

end

end A162956.P14555184900531867306

/-! ## A162956.P13400324854817611903

`A004526(A170868(n)-A170858(n))`
-/

namespace A162956.P13400324854817611903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A170868 n - A170858 n).toNat

end

end A162956.P13400324854817611903

/-! ## A162956.P7734503348330678826

`A025480(A170868(n)-A170858(n))`
-/

namespace A162956.P7734503348330678826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A170868 n - A170858 n).toNat

end

end A162956.P7734503348330678826

/-! ## A162956.P18355461540766516444

`A008619(A170868(n)-A170858(n))-1`
-/

namespace A162956.P18355461540766516444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A170868 n - A170858 n).toNat - 1

end

end A162956.P18355461540766516444

/-! ## A162956.P889972373606833979

`A002265(2*(A170868(n)-A170858(n)))`
-/

namespace A162956.P889972373606833979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * (A170868 n - A170858 n)).toNat

end

end A162956.P889972373606833979

/-!
# A162957: A162956 convolved with (1, 3, 0, 0, 0, ...).

The programs for A162957, there is no canonical definition to state claims against.
-/

/-! ## A162957.P15000225860248559121

`A162956(2^ceil(log2(n+1))+n)`
-/

namespace A162957.P15000225860248559121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162956 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ) + (n : ℚ))).toNat

end

end A162957.P15000225860248559121

/-! ## A162957.P12405051341892016429

`A162956(n+1)+3*A162956(n)`
-/

namespace A162957.P12405051341892016429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162956 (n + 1) + 3 * A162956 n

end

end A162957.P12405051341892016429

/-!
# A162958: Equals A162956 convolved with (1, 3, 3, 3, ...).

The programs for A162958, there is no canonical definition to state claims against.
-/

/-! ## A162958.P17611258116249716375

`∑[A162956(n+1)+2*A162956(n)]`
-/

namespace A162958.P17611258116249716375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162956 (n + 1) + 2 * A162956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162958.P17611258116249716375

/-! ## A162958.P16438188041541582495

`∑[A162956(A004760(2+n))-A162956(n)]`
-/

namespace A162958.P16438188041541582495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162956 (A004760 (2 + n)).toNat - A162956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162958.P16438188041541582495

/-! ## A162958.P2181181560907560306

`∑[A162956(A206332(n+1))-A162956(n)]`
-/

namespace A162958.P2181181560907560306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162956 (A206332 (n + 1)).toNat - A162956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162958.P2181181560907560306

/-! ## A162958.P6304724132432718491

`∑[A162957(n+1)-A162956(n)]`
-/

namespace A162958.P6304724132432718491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162957 (n + 1) - A162956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162958.P6304724132432718491

/-! ## A162958.P4727889022129747096

`∑[A162956(A255310(n+1))-A162956(n)]`
-/

namespace A162958.P4727889022129747096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162956 (A255310 (n + 1)).toNat - A162956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162958.P4727889022129747096

/-!
# A162959: The pairs (x,y) such that (x^2 + y^2)/(x*y + 1) is a perfect square, i.e., 4.

The programs for A162959, the canonical program `A162959.P11587294834534836958` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162959 has offset 1).

The definition of A162959 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162959.P8130337507339657420

`ogf((2x+2x^2)/(1-4x^2+x^4))`
-/

namespace A162959.P8130337507339657420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2] [1, 0, -4, 0, 1] n

end

end A162959.P8130337507339657420

namespace A162959

/-- `ogf((2x+2x^2)/(1-4x^2+x^4))` -/
def P8130337507339657420.Spec : Prop :=
  ∀ n, P8130337507339657420.a n = A162959 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8130337507339657420.correct : P8130337507339657420.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162959, Nat.add_sub_cancel, A162959.P8130337507339657420.a, A162959.P11587294834534836958.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162959

/-! ## A162959.P11587294834534836958

`4*a(n-2)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=2, a(3)=8`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162959

/-- `4*a(n-2)-a(n-4)` -/
def P11587294834534836958.Spec : Prop :=
  ∀ n, P11587294834534836958.a n = A162959 (n + 1)

theorem P11587294834534836958.correct : P11587294834534836958.Spec := by
  intro n
  simp only [A162959, Nat.add_sub_cancel]

end A162959

/-! ## A162959.P16269112835462593998

`A052530(ceil(n/2))`
-/

namespace A162959.P16269112835462593998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 ⌈(n : ℚ) / 2⌉.toNat

end

end A162959.P16269112835462593998

namespace A162959

/-- `A052530(ceil(n/2))` -/
def P16269112835462593998.Spec : Prop :=
  ∀ n, P16269112835462593998.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P2492968291734600287

`A048788(n%2+n)`
-/

namespace A162959.P2492968291734600287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048788 (n % 2 + n)

end

end A162959.P2492968291734600287

namespace A162959

/-- `A048788(n%2+n)` -/
def P2492968291734600287.Spec : Prop :=
  ∀ n, P2492968291734600287.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P8352960324486075705

`A071954(ceil(n/2))-2`
-/

namespace A162959.P8352960324486075705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071954 ⌈(n : ℚ) / 2⌉.toNat - 2

end

end A162959.P8352960324486075705

namespace A162959

/-- `A071954(ceil(n/2))-2` -/
def P8352960324486075705.Spec : Prop :=
  ∀ n, P8352960324486075705.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P9644290587704230897

`2*A001353(ceil(n/2))`
-/

namespace A162959.P9644290587704230897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001353 ⌈(n : ℚ) / 2⌉.toNat

end

end A162959.P9644290587704230897

namespace A162959

/-- `2*A001353(ceil(n/2))` -/
def P9644290587704230897.Spec : Prop :=
  ∀ n, P9644290587704230897.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P14689166887446844164

`2*Δ[A005246(n+1)]`
-/

namespace A162959.P14689166887446844164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A162959.P14689166887446844164

namespace A162959

/-- `2*Δ[A005246(n+1)]` -/
def P14689166887446844164.Spec : Prop :=
  ∀ n, P14689166887446844164.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P15994652313362692323

`A254308(A168237(n+1))`
-/

namespace A162959.P15994652313362692323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254308 (A168237 (n + 1)).toNat

end

end A162959.P15994652313362692323

namespace A162959

/-- `A254308(A168237(n+1))` -/
def P15994652313362692323.Spec : Prop :=
  ∀ n, P15994652313362692323.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P10831058741730817402

`2*A002530(A000035(n)+n)`
-/

namespace A162959.P10831058741730817402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002530 (A000035 n + (n : ℤ)).toNat

end

end A162959.P10831058741730817402

namespace A162959

/-- `2*A002530(A000035(n)+n)` -/
def P10831058741730817402.Spec : Prop :=
  ∀ n, P10831058741730817402.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P11299332132183130911

`A122573(n+4)-A122573(n+2)`
-/

namespace A162959.P11299332132183130911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122573 (n + 4) - A122573 (n + 2)

end

end A162959.P11299332132183130911

namespace A162959

/-- `A122573(n+4)-A122573(n+2)` -/
def P11299332132183130911.Spec : Prop :=
  ∀ n, P11299332132183130911.a n = A162959 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11299332132183130911.correct : P11299332132183130911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162959] [A162959.P11299332132183130911.a, A162959.P11587294834534836958.a] [A122573, A122573.P15973186930101598619.a]

end A162959

/-! ## A162959.P8529322418545774241

`A002530(n+2)-A005246(n+1)`
-/

namespace A162959.P8529322418545774241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (n + 2) - A005246 (n + 1)

end

end A162959.P8529322418545774241

namespace A162959

/-- `A002530(n+2)-A005246(n+1)` -/
def P8529322418545774241.Spec : Prop :=
  ∀ n, P8529322418545774241.a n = A162959 (n + 1)

end A162959

/-! ## A162959.P2623708500756833112

`A143643(n+1)-A002530(n+1)`
-/

namespace A162959.P2623708500756833112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143643 (n + 1) - A002530 (n + 1)

end

end A162959.P2623708500756833112

namespace A162959

/-- `A143643(n+1)-A002530(n+1)` -/
def P2623708500756833112.Spec : Prop :=
  ∀ n, P2623708500756833112.a n = A162959 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2623708500756833112.correct : P2623708500756833112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162959] [A162959.P2623708500756833112.a, A162959.P11587294834534836958.a] [A002530, A002530.P2191391178083288675.a, A143643, A143643.P8174844702871081505.a]

end A162959

/-!
# A162960: Number of reduced words of length n in Coxeter group on 9 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162960, there is no canonical definition to state claims against.
-/

/-! ## A162960.P15749115890448036112

`A022424(n*A371495(n))`
-/

namespace A162960.P15749115890448036112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022424 ((n : ℤ) * A371495 n).toNat

end

end A162960.P15749115890448036112

/-!
# A162961: a(n) is the smallest k such that there exists a permutation b_0, b_1, ... of the maximal prime powers dividing n satisfying b_i | k+i for all i.

The programs for A162961, there is no canonical definition to state claims against.
-/

/-! ## A162961.P11713615509050410046

`1-A182665(A290480(n+1))+n`
-/

namespace A162961.P11713615509050410046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A182665 (A290480 (n + 1)).toNat + (n : ℤ)

end

end A162961.P11713615509050410046

/-! ## A162961.P5094432066791849294

`A344005(n+1)+A069513(A078599(n+1))`
-/

namespace A162961.P5094432066791849294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) + A069513 (A078599 (n + 1)).toNat

end

end A162961.P5094432066791849294

/-! ## A162961.P10807103072654360550

`A034699(n+1)-A226005(A331177(n+1)%A099967(n))`
-/

namespace A162961.P10807103072654360550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1) - A226005 (Int.tmod (A331177 (n + 1)) (A099967 n)).toNat

end

end A162961.P10807103072654360550

/-! ## A162961.P17888110824554639232

`A344005(n+1)+A316223(ceil((n+1)/∏{p}[n+1, (n+1)/#]))`
-/

namespace A162961.P17888110824554639232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) + A316223 ⌈(n + 1 : ℚ) / (∏ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ))⌉.toNat

end

end A162961.P17888110824554639232

/-! ## A162961.P10145746494635808558

`A344005(n+1)+A333381(A297108(n+1))`
-/

namespace A162961.P10145746494635808558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) + A333381 (A297108 (n + 1)).toNat

end

end A162961.P10145746494635808558

/-!
# A162963: a(n) = 5*a(n-2) for n > 2; a(1) = 2, a(2) = 5.

The programs for A162963, the canonical program `A162963.P8989907311462498122` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162963 has offset 1).

The definition of A162963 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-2)` (program `A162963.P8989907311462498122`, by `A162963.P8989907311462498122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A162963.P10960565121299548136

`ogf((2+5x)/(1-5x^2))`
-/

namespace A162963.P10960565121299548136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5] [1, 0, -5] n

end

end A162963.P10960565121299548136

namespace A162963

/-- `ogf((2+5x)/(1-5x^2))` -/
def P10960565121299548136.Spec : Prop :=
  ∀ n, P10960565121299548136.a n = A162963 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10960565121299548136.correct : P10960565121299548136.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162963, Nat.add_sub_cancel, A162963.P10960565121299548136.a, A162963.P8989907311462498122.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162963

/-! ## A162963.P8989907311462498122

`5*a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162963

/-- `5*a(n-2)` -/
def P8989907311462498122.Spec : Prop :=
  ∀ n, (P8989907311462498122.a n : ℤ) = A162963 (n + 1)

theorem P8989907311462498122.correct : P8989907311462498122.Spec := by
  intro n
  simp only [A162963, Nat.add_sub_cancel]

end A162963

/-! ## A162963.P1042754173074626934

`A026383(n+1)`
-/

namespace A162963.P1042754173074626934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026383 (n + 1)

end

end A162963.P1042754173074626934

namespace A162963

/-- `A026383(n+1)` -/
def P1042754173074626934.Spec : Prop :=
  ∀ n, P1042754173074626934.a n = A162963 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1042754173074626934.correct : P1042754173074626934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162963] [A162963.P1042754173074626934.a, A162963.P8989907311462498122.a] [A026383, A026383.P10508355315579602220.a]

end A162963

/-! ## A162963.P16562721692828925825

`(3-(-1)^(n+1))*5^(1/4*(2*(n+1)-1+(-1)^(n+1)))/2`
-/

namespace A162963.P16562721692828925825
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 - (-1) ^ (n + 1) : ℝ) * (5 : ℝ) ^ ((1 : ℚ) / 4 * ((2 * (n + 1) : ℤ) - 1 + (-1) ^ (n + 1) : ℚ) : ℝ) / 2

end

end A162963.P16562721692828925825

namespace A162963

/-- `(3-(-1)^(n+1))*5^(1/4*(2*(n+1)-1+(-1)^(n+1)))/2` -/
def P16562721692828925825.Spec : Prop :=
  ∀ n, P16562721692828925825.a n = (A162963 (n + 1) : ℝ)

end A162963

/-! ## A162963.P451269553689169217

`record[5*T(n-1,k-1)]` with `a(0)=2, a(1)=5`
-/

namespace A162963.P451269553689169217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n f1 =>
  5 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162963.P451269553689169217

namespace A162963

/-- `record[5*T(n-1,k-1)]` -/
def P451269553689169217.Spec : Prop :=
  ∀ n, (P451269553689169217.a n : ℤ) = A162963 (n + 1)

end A162963

/-! ## A162963.P6746030693910283471

`record[5*T(n-1,k)]` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A162963.P6746030693910283471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162963.P6746030693910283471

namespace A162963

/-- `record[5*T(n-1,k)]` -/
def P6746030693910283471.Spec : Prop :=
  ∀ n, (P6746030693910283471.a n : ℤ) = A162963 (n + 1)

end A162963

/-! ## A162963.P17840357227719388563

`∏[n%2/2+2]`
-/

namespace A162963.P17840357227719388563
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℚ) / 2 + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P17840357227719388563

namespace A162963

/-- `∏[n%2/2+2]` -/
def P17840357227719388563.Spec : Prop :=
  ∀ n, P17840357227719388563.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P6284994400991976006

`∏[3-gcd(2, n)/2]`
-/

namespace A162963.P6284994400991976006
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 - (Nat.gcd 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P6284994400991976006

namespace A162963

/-- `∏[3-gcd(2, n)/2]` -/
def P6284994400991976006.Spec : Prop :=
  ∀ n, P6284994400991976006.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P5302161082862360465

`∏[and(1, n)/2+2]`
-/

namespace A162963.P5302161082862360465
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℚ) / 2 + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P5302161082862360465

namespace A162963

/-- `∏[and(1, n)/2+2]` -/
def P5302161082862360465.Spec : Prop :=
  ∀ n, P5302161082862360465.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P2598289569273974929

`∏[5/a(n-1)]` with `a(0)=2`
-/

namespace A162963.P2598289569273974929
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f1 =>
  5 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P2598289569273974929

namespace A162963

/-- `∏[5/a(n-1)]` -/
def P2598289569273974929.Spec : Prop :=
  ∀ n, P2598289569273974929.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P11420221143151910704

`∏[(5-and(1, n-1))/2]`
-/

namespace A162963.P11420221143151910704
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 - Int.land 1 ((n : ℤ) - 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P11420221143151910704

namespace A162963

/-- `∏[(5-and(1, n-1))/2]` -/
def P11420221143151910704.Spec : Prop :=
  ∀ n, P11420221143151910704.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P12593090953303498490

`∏[(gcd(n+1, n+3)+3)/2]`
-/

namespace A162963.P12593090953303498490
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (n + 1) (n + 3) + 3 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P12593090953303498490

namespace A162963

/-- `∏[(gcd(n+1, n+3)+3)/2]` -/
def P12593090953303498490.Spec : Prop :=
  ∀ n, P12593090953303498490.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P2785399714835370602

`∏[3-(n+2)/lcm(2, n+2)]`
-/

namespace A162963.P2785399714835370602
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 - (n + 2 : ℚ) / (Nat.lcm 2 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P2785399714835370602

namespace A162963

/-- `∏[3-(n+2)/lcm(2, n+2)]` -/
def P2785399714835370602.Spec : Prop :=
  ∀ n, P2785399714835370602.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P8554766381223798973

`∏[(or(1, n+1)-(n-3))/2]`
-/

namespace A162963.P8554766381223798973
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 (n + 1) : ℤ) - ((n : ℤ) - 3) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P8554766381223798973

namespace A162963

/-- `∏[(or(1, n+1)-(n-3))/2]` -/
def P8554766381223798973.Spec : Prop :=
  ∀ n, P8554766381223798973.a n = (A162963 (n + 1) : ℚ)

end A162963

/-! ## A162963.P2663645804535089643

`a(n-2)+a(n-2)/(1/2)²` with `a(0)=2, a(1)=5`
-/

namespace A162963.P2663645804535089643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 2) + a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A162963.P2663645804535089643

namespace A162963

/-- `a(n-2)+a(n-2)/(1/2)²` -/
def P2663645804535089643.Spec : Prop :=
  ∀ n, P2663645804535089643.a n = (A162963 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2663645804535089643.correct : P2663645804535089643.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162963] [A162963.P2663645804535089643.a, A162963.P8989907311462498122.a] []

end A162963

/-! ## A162963.P7595304195944690786

`∑[A056487(n)]+1`
-/

namespace A162963.P7595304195944690786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056487 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A162963.P7595304195944690786

namespace A162963

/-- `∑[A056487(n)]+1` -/
def P7595304195944690786.Spec : Prop :=
  ∀ n, P7595304195944690786.a n = A162963 (n + 1)

end A162963

/-! ## A162963.P10799590643343403186

`gcd(2, n)*A056451(n)`
-/

namespace A162963.P10799590643343403186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A056451 n

end

end A162963.P10799590643343403186

namespace A162963

/-- `gcd(2, n)*A056451(n)` -/
def P10799590643343403186.Spec : Prop :=
  ∀ n, P10799590643343403186.a n = A162963 (n + 1)

end A162963

/-! ## A162963.P6365184221467921819

`record[A026383(abs(1-n))]`
-/

namespace A162963.P6365184221467921819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026383 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162963.P6365184221467921819

namespace A162963

/-- `record[A026383(abs(1-n))]` -/
def P6365184221467921819.Spec : Prop :=
  ∀ n, P6365184221467921819.a n = A162963 (n + 1)

end A162963

/-! ## A162963.P4379643637903002233

`∑[A140730(2*n)]+1`
-/

namespace A162963.P4379643637903002233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140730 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A162963.P4379643637903002233

namespace A162963

/-- `∑[A140730(2*n)]+1` -/
def P4379643637903002233.Spec : Prop :=
  ∀ n, P4379643637903002233.a n = A162963 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4379643637903002233.correct : P4379643637903002233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162963] [A162963.P4379643637903002233.f1, A162963.P4379643637903002233.a, A162963.P8989907311462498122.a] [A140730, A140730.P4706380302910771094.a]

end A162963

/-! ## A162963.P12646602713147265872

`∏[A010693(n)/2+1]`
-/

namespace A162963.P12646602713147265872
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010693 n : ℚ) / 2 + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162963.P12646602713147265872

namespace A162963

/-- `∏[A010693(n)/2+1]` -/
def P12646602713147265872.Spec : Prop :=
  ∀ n, P12646602713147265872.a n = (A162963 (n + 1) : ℚ)

end A162963

/-!
# A162964: a(n) = sigma(sigma(sigma(sigma(sigma(n))))).

The programs for A162964, the canonical program `A162964.P17591131160355510349` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162964 has offset 1).

The definition of A162964 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A000203(A000203(A000203(A000203(n+1)))))` (program `A162964.P17591131160355510349`, by `A162964.P17591131160355510349.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A162964.P17591131160355510349

`A000203(A000203(A000203(A000203(A000203(n+1)))))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162964

/-- `A000203(A000203(A000203(A000203(A000203(n+1)))))` -/
def P17591131160355510349.Spec : Prop :=
  ∀ n, P17591131160355510349.a n = A162964 (n + 1)

theorem P17591131160355510349.correct : P17591131160355510349.Spec := by
  intro n
  simp only [A162964, Nat.add_sub_cancel]

end A162964

/-! ## A162964.P13709582213829668647

`∑{d}[A129076(n+1), #]`
-/

namespace A162964.P13709582213829668647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129076 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A162964.P13709582213829668647

namespace A162964

/-- `∑{d}[A129076(n+1), #]` -/
def P13709582213829668647.Spec : Prop :=
  ∀ n, (P13709582213829668647.a n : ℤ) = A162964 (n + 1)

end A162964

/-! ## A162964.P9988778418125021117

`∑{d}[∑{d}[A066971(1+n), #], #]`
-/

namespace A162964.P9988778418125021117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066971 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A162964.P9988778418125021117

namespace A162964

/-- `∑{d}[∑{d}[A066971(1+n), #], #]` -/
def P9988778418125021117.Spec : Prop :=
  ∀ n, (P9988778418125021117.a n : ℤ) = A162964 (n + 1)

end A162964

/-! ## A162964.P7701445067776671911

`∑{d}[∑{d}[∑{d}[A051027(n+1), #], #], #]`
-/

namespace A162964.P7701445067776671911
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n).natAbs, d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A162964.P7701445067776671911

namespace A162964

/-- `∑{d}[∑{d}[∑{d}[A051027(n+1), #], #], #]` -/
def P7701445067776671911.Spec : Prop :=
  ∀ n, (P7701445067776671911.a n : ℤ) = A162964 (n + 1)

end A162964

/-! ## A162964.P17053193088670135522

`A129076(∑{d}[n+1, #])`
-/

namespace A162964.P17053193088670135522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129076 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A162964.P17053193088670135522

namespace A162964

/-- `A129076(∑{d}[n+1, #])` -/
def P17053193088670135522.Spec : Prop :=
  ∀ n, P17053193088670135522.a n = A162964 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17053193088670135522.correct : P17053193088670135522.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162964] [A162964.P17053193088670135522.f1, A162964.P17053193088670135522.a, A162964.P17591131160355510349.a] []

end A162964

/-! ## A162964.P6465273400084032194

`A066971(A051027(n+1))`
-/

namespace A162964.P6465273400084032194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066971 (A051027 (n + 1)).toNat

end

end A162964.P6465273400084032194

namespace A162964

/-- `A066971(A051027(n+1))` -/
def P6465273400084032194.Spec : Prop :=
  ∀ n, P6465273400084032194.a n = A162964 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6465273400084032194.correct : P6465273400084032194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162964] [A162964.P6465273400084032194.a, A162964.P17591131160355510349.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051027, A051027.P5984083100296461897.a, A066971, A066971.P12697853395894653313.a]

end A162964

/-! ## A162964.P7792519269421903416

`A000203(A000203(A066971(n+1)))`
-/

namespace A162964.P7792519269421903416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000203 (A066971 (n + 1)).toNat).toNat

end

end A162964.P7792519269421903416

namespace A162964

/-- `A000203(A000203(A066971(n+1)))` -/
def P7792519269421903416.Spec : Prop :=
  ∀ n, P7792519269421903416.a n = A162964 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7792519269421903416.correct : P7792519269421903416.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162964] [A162964.P7792519269421903416.a, A162964.P17591131160355510349.a] []

end A162964

/-! ## A162964.P13516250941797501978

`A051027(A051027(∑{d}[n+1, #]))`
-/

namespace A162964.P13516250941797501978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (A051027 (∑ d ∈ Nat.divisors (f1 n), d)).toNat

end

end A162964.P13516250941797501978

namespace A162964

/-- `A051027(A051027(∑{d}[n+1, #]))` -/
def P13516250941797501978.Spec : Prop :=
  ∀ n, P13516250941797501978.a n = A162964 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13516250941797501978.correct : P13516250941797501978.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162964] [A162964.P13516250941797501978.f1, A162964.P13516250941797501978.a, A162964.P17591131160355510349.a] []

end A162964

/-!
# A162966: Union of 1 and nonsquarefree numbers (A013929).

The programs for A162966, the canonical program `A162966.P5907580516438179926` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162966 has offset 1).

The definition of A162966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162966.P7332162190947358449

`lt[acot(n), A087049(n)]`
-/

namespace A162966.P7332162190947358449
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A162966.P7332162190947358449

namespace A162966

/-- `lt[acot(n), A087049(n)]` -/
def P7332162190947358449.Spec : Prop :=
  ∀ n, (P7332162190947358449.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P5907580516438179926

`record[C(A105570(1+n), n)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162966

/-- `record[C(A105570(1+n), n)]` -/
def P5907580516438179926.Spec : Prop :=
  ∀ n, (P5907580516438179926.a n : ℤ) = A162966 (n + 1)

theorem P5907580516438179926.correct : P5907580516438179926.Spec := by
  intro n
  simp only [A162966, Nat.add_sub_cancel]

end A162966

/-! ## A162966.P8002472161849300088

`eq[1, A087049(n+1)]+1`
-/

namespace A162966.P8002472161849300088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162966.P8002472161849300088

namespace A162966

/-- `eq[1, A087049(n+1)]+1` -/
def P8002472161849300088.Spec : Prop :=
  ∀ n, (P8002472161849300088.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P2182967243193812323

`lt[(n-2)%2, A105570(n)]`
-/

namespace A162966.P2182967243193812323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 2) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A162966.P2182967243193812323

namespace A162966

/-- `lt[(n-2)%2, A105570(n)]` -/
def P2182967243193812323.Spec : Prop :=
  ∀ n, (P2182967243193812323.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P973219754798348657

`∪[9^n, A013929(n+1)]`
-/

namespace A162966.P973219754798348657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162966.P973219754798348657

namespace A162966

/-- `∪[9^n, A013929(n+1)]` -/
def P973219754798348657.Spec : Prop :=
  ∀ n, (P973219754798348657.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P13921334557259147811

`comp[A005117(n+2)-1]+1`
-/

namespace A162966.P13921334557259147811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A162966.P13921334557259147811

namespace A162966

/-- `comp[A005117(n+2)-1]+1` -/
def P13921334557259147811.Spec : Prop :=
  ∀ n, (P13921334557259147811.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P12991892227949396100

`comp[A007947(2+n)-1]+1`
-/

namespace A162966.P12991892227949396100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (2 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A162966.P12991892227949396100

namespace A162966

/-- `comp[A007947(2+n)-1]+1` -/
def P12991892227949396100.Spec : Prop :=
  ∀ n, (P12991892227949396100.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P9596192719497825211

`record[gcd(n+1, A008683(n+1))]`
-/

namespace A162966.P9596192719497825211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A008683 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162966.P9596192719497825211

namespace A162966

/-- `record[gcd(n+1, A008683(n+1))]` -/
def P9596192719497825211.Spec : Prop :=
  ∀ n, (P9596192719497825211.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P16911473313343549095

`lt[1, A347439(n+1)+1]+1`
-/

namespace A162966.P16911473313343549095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347439 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A162966.P16911473313343549095

namespace A162966

/-- `lt[1, A347439(n+1)+1]+1` -/
def P16911473313343549095.Spec : Prop :=
  ∀ n, (P16911473313343549095.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P3569110703293494481

`A065642(A362041(n))`
-/

namespace A162966.P3569110703293494481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (A362041 n).toNat

end

end A162966.P3569110703293494481

namespace A162966

/-- `A065642(A362041(n))` -/
def P3569110703293494481.Spec : Prop :=
  ∀ n, P3569110703293494481.a n = A162966 (n + 1)

end A162966

/-! ## A162966.P13010565014483652497

`eq[A087049(n), A132126(n+1)]`
-/

namespace A162966.P13010565014483652497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162966.P13010565014483652497

namespace A162966

/-- `eq[A087049(n), A132126(n+1)]` -/
def P13010565014483652497.Spec : Prop :=
  ∀ n, (P13010565014483652497.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P7310758797250320704

`∪[A013929(n+1), A001249(n)]`
-/

namespace A162966.P7310758797250320704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001249 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162966.P7310758797250320704

namespace A162966

/-- `∪[A013929(n+1), A001249(n)]` -/
def P7310758797250320704.Spec : Prop :=
  ∀ n, (P7310758797250320704.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P2793740352104360429

`∪[A013929(n+1), A001386(n)]`
-/

namespace A162966.P2793740352104360429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001386 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162966.P2793740352104360429

namespace A162966

/-- `∪[A013929(n+1), A001386(n)]` -/
def P2793740352104360429.Spec : Prop :=
  ∀ n, (P2793740352104360429.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P5161301373637786002

`∪[A013929(n+1), A006414(n)]`
-/

namespace A162966.P5161301373637786002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006414 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162966.P5161301373637786002

namespace A162966

/-- `∪[A013929(n+1), A006414(n)]` -/
def P5161301373637786002.Spec : Prop :=
  ∀ n, (P5161301373637786002.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P14939404800427475118

`∪[A013929(n+1), A007204(n)]`
-/

namespace A162966.P14939404800427475118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007204 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162966.P14939404800427475118

namespace A162966

/-- `∪[A013929(n+1), A007204(n)]` -/
def P14939404800427475118.Spec : Prop :=
  ∀ n, (P14939404800427475118.a n : ℤ) = A162966 (n + 1)

end A162966

/-! ## A162966.P5011646025578904942

`filter[A018252(n+1), A087049(#)]`
-/

namespace A162966.P5011646025578904942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A162966.P5011646025578904942

namespace A162966

/-- `filter[A018252(n+1), A087049(#)]` -/
def P5011646025578904942.Spec : Prop :=
  ∀ n, P5011646025578904942.a n = A162966 (n + 1)

end A162966

/-! ## A162966.P15049196772773714995

`record[A088609(n+1)]`
-/

namespace A162966.P15049196772773714995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162966.P15049196772773714995

namespace A162966

/-- `record[A088609(n+1)]` -/
def P15049196772773714995.Spec : Prop :=
  ∀ n, P15049196772773714995.a n = A162966 (n + 1)

end A162966

/-! ## A162966.P5381772765887220725

`A088609(A005117(n+1))`
-/

namespace A162966.P5381772765887220725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088609 (A005117 (n + 1)).toNat

end

end A162966.P5381772765887220725

namespace A162966

/-- `A088609(A005117(n+1))` -/
def P5381772765887220725.Spec : Prop :=
  ∀ n, P5381772765887220725.a n = A162966 (n + 1)

end A162966

/-! ## A162966.P5304626055863965079

`filter[A088609(n+1), A087049(#)]`
-/

namespace A162966.P5304626055863965079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A162966.P5304626055863965079

namespace A162966

/-- `filter[A088609(n+1), A087049(#)]` -/
def P5304626055863965079.Spec : Prop :=
  ∀ n, P5304626055863965079.a n = A162966 (n + 1)

end A162966

/-! ## A162966.P16172948484781992839

`record[A088610(1+n)]`
-/

namespace A162966.P16172948484781992839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088610 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162966.P16172948484781992839

namespace A162966

/-- `record[A088610(1+n)]` -/
def P16172948484781992839.Spec : Prop :=
  ∀ n, P16172948484781992839.a n = A162966 (n + 1)

end A162966

/-! ## A162966.P17820007944878766298

`comp[fp[∏{p}[n, #]]]`
-/

namespace A162966.P17820007944878766298
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A162966.P17820007944878766298

namespace A162966

/-- `comp[fp[∏{p}[n, #]]]` -/
def P17820007944878766298.Spec : Prop :=
  ∀ n, (P17820007944878766298.a n : ℤ) = A162966 (n + 1)

end A162966

/-!
# A162968: Number of pairs of consecutive non-fixed points in all permutations of {1,2,...,n}.

The programs for A162968, the canonical program `A162968.P10514251074570027511` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162968 has offset 2).

The definition of A162968 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162968.P10514251074570027511

`(n+1)!*((n+2)²-3*(n+2)+3)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162968

/-- `(n+1)!*((n+2)²-3*(n+2)+3)` -/
def P10514251074570027511.Spec : Prop :=
  ∀ n, P10514251074570027511.a n = A162968 (n + 2)

theorem P10514251074570027511.correct : P10514251074570027511.Spec := by
  intro n
  simp only [A162968, Nat.add_sub_cancel]

end A162968

/-! ## A162968.P9106477401452530399

`A001564(n)*(n+1)`
-/

namespace A162968.P9106477401452530399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001564 n * (n + 1 : ℤ)

end

end A162968.P9106477401452530399

namespace A162968

/-- `A001564(n)*(n+1)` -/
def P9106477401452530399.Spec : Prop :=
  ∀ n, P9106477401452530399.a n = A162968 (n + 2)

end A162968

/-! ## A162968.P14901470636225058697

`Δ[(n²-1)*n!]`
-/

namespace A162968.P14901470636225058697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - 1) * (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162968.P14901470636225058697

namespace A162968

/-- `Δ[(n²-1)*n!]` -/
def P14901470636225058697.Spec : Prop :=
  ∀ n, P14901470636225058697.a n = A162968 (n + 2)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P14901470636225058697.correct : P14901470636225058697.Spec := by
  intro n
  simp only [A162968, Nat.add_sub_cancel, A162968.P14901470636225058697.f1, A162968.P14901470636225058697.a, A162968.P10514251074570027511.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A162968

/-! ## A162968.P3567146078523014882

`(1+n)*Δ[Δ[n!]]`
-/

namespace A162968.P3567146078523014882
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (f1 (n + 1) - f1 n)

end

end A162968.P3567146078523014882

namespace A162968

/-- `(1+n)*Δ[Δ[n!]]` -/
def P3567146078523014882.Spec : Prop :=
  ∀ n, P3567146078523014882.a n = A162968 (n + 2)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P3567146078523014882.correct : P3567146078523014882.Spec := by
  intro n
  simp only [A162968, Nat.add_sub_cancel, A162968.P3567146078523014882.f2, A162968.P3567146078523014882.f1, A162968.P3567146078523014882.a, A162968.P10514251074570027511.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A162968

/-! ## A162968.P1964895255080362163

`Δ[∏[n+1]*(n-1)]`
-/

namespace A162968.P1964895255080362163
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162968.P1964895255080362163

namespace A162968

/-- `Δ[∏[n+1]*(n-1)]` -/
def P1964895255080362163.Spec : Prop :=
  ∀ n, P1964895255080362163.a n = A162968 (n + 2)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P1964895255080362163.correct : P1964895255080362163.Spec := by
  intro n
  simp only [A162968, Nat.add_sub_cancel, A162968.P1964895255080362163.f2, A162968.P1964895255080362163.f1, A162968.P1964895255080362163.a, A162968.P10514251074570027511.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A162968

/-! ## A162968.P3563446228991560174

`(fp[sqrt(n)]+n)*(n+1)!`
-/

namespace A162968.P3563446228991560174
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + n) * Nat.factorial (n + 1)

end

end A162968.P3563446228991560174

namespace A162968

/-- `(fp[sqrt(n)]+n)*(n+1)!` -/
def P3563446228991560174.Spec : Prop :=
  ∀ n, (P3563446228991560174.a n : ℤ) = A162968 (n + 2)

end A162968

/-! ## A162968.P10862014076580413748

`(∑[2*n]+1)*(1+n)!`
-/

namespace A162968.P10862014076580413748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * Nat.factorial (1 + n)

end

end A162968.P10862014076580413748

namespace A162968

/-- `(∑[2*n]+1)*(1+n)!` -/
def P10862014076580413748.Spec : Prop :=
  ∀ n, (P10862014076580413748.a n : ℤ) = A162968 (n + 2)

end A162968

/-! ## A162968.P13679583871430846747

`(n+1)!*or(1, n²+n)`
-/

namespace A162968.P13679583871430846747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) * Nat.lor 1 (n ^ 2 + n)

end

end A162968.P13679583871430846747

namespace A162968

/-- `(n+1)!*or(1, n²+n)` -/
def P13679583871430846747.Spec : Prop :=
  ∀ n, (P13679583871430846747.a n : ℤ) = A162968 (n + 2)

end A162968

/-! ## A162968.P15509481688910463912

`(n+1)!*xor(1, n²+n)`
-/

namespace A162968.P15509481688910463912
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) * Nat.xor 1 (n ^ 2 + n)

end

end A162968.P15509481688910463912

namespace A162968

/-- `(n+1)!*xor(1, n²+n)` -/
def P15509481688910463912.Spec : Prop :=
  ∀ n, (P15509481688910463912.a n : ℤ) = A162968 (n + 2)

end A162968

/-! ## A162968.P14125035220305902596

`abs(((n+1)²-n)*(n+1)!)`
-/

namespace A162968.P14125035220305902596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(((n + 1) ^ 2 : ℤ) - (n : ℤ)) * (Nat.factorial (n + 1) : ℤ)|

end

end A162968.P14125035220305902596

namespace A162968

/-- `abs(((n+1)²-n)*(n+1)!)` -/
def P14125035220305902596.Spec : Prop :=
  ∀ n, P14125035220305902596.a n = A162968 (n + 2)

end A162968

/-!
# A162969: Number of permutations of {1,2,...,n} in which the fixed points and the non-fixed points alternate.

The programs for A162969, the canonical program `A162969.P4444035939304920594` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162969 has offset 0).

The definition of A162969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162969.P4444035939304920594

`A000166(floor(n/2))+A000166(A065033(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162969

/-- `A000166(floor(n/2))+A000166(A065033(n))` -/
def P4444035939304920594.Spec : Prop :=
  ∀ n, P4444035939304920594.a n = A162969 n

theorem P4444035939304920594.correct : P4444035939304920594.Spec := by
  intro n
  simp only [A162969]

end A162969

/-! ## A162969.P16397228880215993725

`A000166(A065033(n))+A000166(A004526(n))`
-/

namespace A162969.P16397228880215993725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (A065033 n).toNat + A000166 (A004526 n).toNat

end

end A162969.P16397228880215993725

namespace A162969

/-- `A000166(A065033(n))+A000166(A004526(n))` -/
def P16397228880215993725.Spec : Prop :=
  ∀ n, P16397228880215993725.a n = A162969 n

/-- Found by the tactic `unfold_references`. -/
theorem P16397228880215993725.correct : P16397228880215993725.Spec := by
  intro n
  simp only [A162969, Nat.add_sub_cancel, A162969.P16397228880215993725.a, A162969.P4444035939304920594.a, A000166, A000166.P17301805902585999237.a, A004526, A004526.P10084182425416171735.a, A065033, A065033.P13150710762287634520.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162969

/-!
# A162970: Number of 2-cycles in all involutions of {1,2,...,n}.

The programs for A162970, the canonical program `A162970.P15840789546435424908` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162970 has offset 1).

The definition of A162970 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162970.P15840789546435424908

`(n+1)/(n-1)*(a(n-1)+n*a(n-2))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162970

/-- `(n+1)/(n-1)*(a(n-1)+n*a(n-2))` -/
def P15840789546435424908.Spec : Prop :=
  ∀ n, P15840789546435424908.a n = (A162970 (n + 1) : ℚ)

end A162970

/-! ## A162970.P9272380959886630790

`∑[n]*A000085(abs(1-n))`
-/

namespace A162970.P9272380959886630790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000085 |1 - (n : ℤ)|.toNat

end

end A162970.P9272380959886630790

namespace A162970

/-- `∑[n]*A000085(abs(1-n))` -/
def P9272380959886630790.Spec : Prop :=
  ∀ n, P9272380959886630790.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P16859432175333274369

`(1+n)/2*Δ[A000085(n)]`
-/

namespace A162970.P16859432175333274369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A162970.P16859432175333274369

namespace A162970

/-- `(1+n)/2*Δ[A000085(n)]` -/
def P16859432175333274369.Spec : Prop :=
  ∀ n, P16859432175333274369.a n = (A162970 (n + 1) : ℚ)

end A162970

/-! ## A162970.P18104050357475989272

`A161125(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A162970.P18104050357475989272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A161125 (n + 1) - a (n - 1)

end

end A162970.P18104050357475989272

namespace A162970

/-- `A161125(n+1)-a(n-1)` -/
def P18104050357475989272.Spec : Prop :=
  ∀ n, P18104050357475989272.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P14302697152683587024

`∑[n]*A099020(A161680(n))`
-/

namespace A162970.P14302697152683587024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A099020 (A161680 n).toNat

end

end A162970.P14302697152683587024

namespace A162970

/-- `∑[n]*A099020(A161680(n))` -/
def P14302697152683587024.Spec : Prop :=
  ∀ n, P14302697152683587024.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P8683522595550243336

`A189940(n+1)-A013989(n)`
-/

namespace A162970.P8683522595550243336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189940 (n + 1) - A013989 n

end

end A162970.P8683522595550243336

namespace A162970

/-- `A189940(n+1)-A013989(n)` -/
def P8683522595550243336.Spec : Prop :=
  ∀ n, P8683522595550243336.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P1788347572908730971

`A000085(abs(1-n))*A000217(n)`
-/

namespace A162970.P1788347572908730971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 |1 - (n : ℤ)|.toNat * A000217 n

end

end A162970.P1788347572908730971

namespace A162970

/-- `A000085(abs(1-n))*A000217(n)` -/
def P1788347572908730971.Spec : Prop :=
  ∀ n, P1788347572908730971.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P17071544434556694136

`Δ[(A013989(n)-A245176(n))/2]`
-/

namespace A162970.P17071544434556694136
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013989 n - A245176 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162970.P17071544434556694136

namespace A162970

/-- `Δ[(A013989(n)-A245176(n))/2]` -/
def P17071544434556694136.Spec : Prop :=
  ∀ n, P17071544434556694136.a n = (A162970 (n + 1) : ℚ)

end A162970

/-! ## A162970.P4548794275487049640

`A013989(n+1)-A001475(n+2)`
-/

namespace A162970.P4548794275487049640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013989 (n + 1) - A001475 (n + 2)

end

end A162970.P4548794275487049640

namespace A162970

/-- `A013989(n+1)-A001475(n+2)` -/
def P4548794275487049640.Spec : Prop :=
  ∀ n, P4548794275487049640.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P15928132475459407692

`A001475(n+2)-A000085(n+2)`
-/

namespace A162970.P15928132475459407692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001475 (n + 2) - A000085 (n + 2)

end

end A162970.P15928132475459407692

namespace A162970

/-- `A001475(n+2)-A000085(n+2)` -/
def P15928132475459407692.Spec : Prop :=
  ∀ n, P15928132475459407692.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P13038928943228430237

`Δ[A001475(n+1)]-A001475(n+1)`
-/

namespace A162970.P13038928943228430237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001475 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001475 (n + 1)

end

end A162970.P13038928943228430237

namespace A162970

/-- `Δ[A001475(n+1)]-A001475(n+1)` -/
def P13038928943228430237.Spec : Prop :=
  ∀ n, P13038928943228430237.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P13214317210501685823

`A001475(n+2)-2*A001475(n+1)`
-/

namespace A162970.P13214317210501685823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001475 (n + 2) - 2 * A001475 (n + 1)

end

end A162970.P13214317210501685823

namespace A162970

/-- `A001475(n+2)-2*A001475(n+1)` -/
def P13214317210501685823.Spec : Prop :=
  ∀ n, P13214317210501685823.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P10461986801234905143

`A099020(A161680(n))*A161680(n+1)`
-/

namespace A162970.P10461986801234905143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099020 (A161680 n).toNat * A161680 (n + 1)

end

end A162970.P10461986801234905143

namespace A162970

/-- `A099020(A161680(n))*A161680(n+1)` -/
def P10461986801234905143.Spec : Prop :=
  ∀ n, P10461986801234905143.a n = A162970 (n + 1)

end A162970

/-! ## A162970.P10512832850075722301

`A000217(n)*A099020(A000217(n)-n)`
-/

namespace A162970.P10512832850075722301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A099020 (A000217 n - (n : ℤ)).toNat

end

end A162970.P10512832850075722301

namespace A162970

/-- `A000217(n)*A099020(A000217(n)-n)` -/
def P10512832850075722301.Spec : Prop :=
  ∀ n, P10512832850075722301.a n = A162970 (n + 1)

end A162970

/-!
# A162971: Triangle read by rows: T(n,k) is number of non-derangement permutations of {1,2,...,n} having k cycles (1 <= k <= n).

The programs for A162971, there is no canonical definition to state claims against.
-/

/-! ## A162971.P1793406965233582807

`A249870(A383206(n))`
-/

namespace A162971.P1793406965233582807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249870 (A383206 n).toNat

end

end A162971.P1793406965233582807

/-! ## A162971.P13463572204969838758

`A126071(A098436(n))*A215977(n)`
-/

namespace A162971.P13463572204969838758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126071 (A098436 n).toNat * A215977 n

end

end A162971.P13463572204969838758

/-! ## A162971.P15427212552792053464

`A135385(abs(A129818(n)))+A113081(n)`
-/

namespace A162971.P15427212552792053464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135385 |A129818 n|.toNat + A113081 n

end

end A162971.P15427212552792053464

/-! ## A162971.P11241753121139697273

`A324162(n)+A265605(A008292(n+1))`
-/

namespace A162971.P11241753121139697273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324162 n + A265605 (A008292 (n + 1)).toNat

end

end A162971.P11241753121139697273

/-! ## A162971.P2407245417256121628

`A353853(A231246(n+1)+A215977(n))`
-/

namespace A162971.P2407245417256121628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353853 (A231246 (n + 1) + A215977 n).toNat

end

end A162971.P2407245417256121628

/-!
# A162972: Number of cycles in all non-derangement permutations of {1,2,...,n}.

The programs for A162972, there is no canonical definition to state claims against.
-/

/-! ## A162972.P1777653919349173872

`Δ[A097422(n)]-A162973(n+1)`
-/

namespace A162972.P1777653919349173872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A162973 (n + 1)

end

end A162972.P1777653919349173872

/-! ## A162972.P12062140680826305503

`A000254(1+n)-A162973(n+1)`
-/

namespace A162972.P12062140680826305503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000254 (1 + n) - A162973 (n + 1)

end

end A162972.P12062140680826305503

/-! ## A162972.P9933442754114866003

`record[Δ[A067176(n)]]-A162973(n+1)`
-/

namespace A162972.P9933442754114866003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067176 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A162973 (n + 1)

end

end A162972.P9933442754114866003

/-! ## A162972.P8344455103895543487

`Δ[A097422(n)]-n*A298012(n+1)`
-/

namespace A162972.P8344455103895543487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n : ℤ) * A298012 (n + 1)

end

end A162972.P8344455103895543487

/-! ## A162972.P329899390020145774

`A000254(n+1)-n*A298012(n+1)`
-/

namespace A162972.P329899390020145774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000254 (n + 1) - (n : ℤ) * A298012 (n + 1)

end

end A162972.P329899390020145774

/-!
# A162973: Number of cycles in all derangement permutations of {1,2,...,n}.

The programs for A162973, the canonical program `A162973.P6116263657603422704` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162973 has offset 1).

The definition of A162973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162973.P6116263657603422704

`∑{#}[n-1, (n+1)!/((#+2)*(n+1-(#+2))!)*A000166(n+1-(#+2))]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162973

/-- `∑{#}[n-1, (n+1)!/((#+2)*(n+1-(#+2))!)*A000166(n+1-(#+2))]` -/
def P6116263657603422704.Spec : Prop :=
  ∀ n, P6116263657603422704.a n = (A162973 (n + 1) : ℚ)

end A162973

/-! ## A162973.P3804442975740633198

`A000254(n+1)-A162972(n+1)`
-/

namespace A162973.P3804442975740633198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000254 (n + 1) - A162972 (n + 1)

end

end A162973.P3804442975740633198

namespace A162973

/-- `A000254(n+1)-A162972(n+1)` -/
def P3804442975740633198.Spec : Prop :=
  ∀ n, P3804442975740633198.a n = A162973 (n + 1)

end A162973

/-! ## A162973.P11685077436082762654

`Δ[A097422(n)]-A162972(n+1)`
-/

namespace A162973.P11685077436082762654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A162972 (n + 1)

end

end A162973.P11685077436082762654

namespace A162973

/-- `Δ[A097422(n)]-A162972(n+1)` -/
def P11685077436082762654.Spec : Prop :=
  ∀ n, P11685077436082762654.a n = A162973 (n + 1)

end A162973

/-! ## A162973.P11821837705652302664

`A000254(or(n+1, 2^val(n+1, 2)))%A162972(n+1)`
-/

namespace A162973.P11821837705652302664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000254 (Nat.lor (n + 1) (2 ^ SequenceMachineLib.valuation (n + 1) 2))) (A162972 (n + 1))

end

end A162973.P11821837705652302664

namespace A162973

/-- `A000254(or(n+1, 2^val(n+1, 2)))%A162972(n+1)` -/
def P11821837705652302664.Spec : Prop :=
  ∀ n, P11821837705652302664.a n = A162973 (n + 1)

end A162973

/-! ## A162973.P1603741493778464115

`A000254(A000027(n+1))%A162972(n+1)`
-/

namespace A162973.P1603741493778464115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000254 (A000027 (n + 1)).toNat) (A162972 (n + 1))

end

end A162973.P1603741493778464115

namespace A162973

/-- `A000254(A000027(n+1))%A162972(n+1)` -/
def P1603741493778464115.Spec : Prop :=
  ∀ n, P1603741493778464115.a n = A162973 (n + 1)

end A162973

/-!
# A162976: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} having k double descents and initial descents (n>=0; 0<=k<=max(0,n-1)) [we say that i is a doubledescent of a permutation p if p(i) > p(i+1) > p(i+2); we say that a permutation p has an initial descent if p(1) > p(2)].

The programs for A162976, there is no canonical definition to state claims against.
-/

/-! ## A162976.P1386544711792828257

`or(A103634(A022167(n)), A144048(n))`
-/

namespace A162976.P1386544711792828257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A103634 (A022167 n).toNat) (A144048 n)

end

end A162976.P1386544711792828257

/-! ## A162976.P12179926304022355536

`or(A103634(A147565(n)), A144048(n))`
-/

namespace A162976.P12179926304022355536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A103634 (A147565 n).toNat) (A144048 n)

end

end A162976.P12179926304022355536

/-! ## A162976.P2929012469021523306

`A330236(A121581(n+1)*A208615(n))`
-/

namespace A162976.P2929012469021523306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330236 (A121581 (n + 1) * A208615 n).toNat

end

end A162976.P2929012469021523306

/-!
# A162977: Number of fixed points in all reverse alternating (i.e., up-down) permutations of {1,2,...,n}.

The programs for A162977, there is no canonical definition to state claims against.
-/

/-! ## A162977.P2470554301125917740

`A080605(A372194(n+3))-n²`
-/

namespace A162977.P2470554301125917740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080605 (A372194 (n + 3)).toNat - (n ^ 2 : ℤ)

end

end A162977.P2470554301125917740

/-! ## A162977.P3732485549969580552

`A065382(A076025(n)+A008281(n))`
-/

namespace A162977.P3732485549969580552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065382 (A076025 n + A008281 n).toNat

end

end A162977.P3732485549969580552

/-!
# A162978: Number of fixed points in all alternating (i.e., down-up) permutations of {1,2,...,n}.

The programs for A162978, there is no canonical definition to state claims against.
-/

/-! ## A162978.P5609108071903941231

`A398960(∑[A399008(n)!])`
-/

namespace A162978.P5609108071903941231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A399008 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398960 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A162978.P5609108071903941231

/-! ## A162978.P15921546649932877415

`A260189(4*A270436(n+1))`
-/

namespace A162978.P15921546649932877415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260189 (4 * A270436 (n + 1)).toNat

end

end A162978.P15921546649932877415

/-!
# A162981: Number of Dyck paths with no UUU's and no DDD's of semilength n and having k returns to the x-axis (1 <= k <= n; U=(1,1), D=(1,-1)).

The programs for A162981, there is no canonical definition to state claims against.
-/

/-! ## A162981.P17247242965947991850

`A124778(A064645(n))*A306405(n+1)`
-/

namespace A162981.P17247242965947991850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A064645 n).toNat * A306405 (n + 1)

end

end A162981.P17247242965947991850

/-! ## A162981.P7280364789844506017

`A124778(A258709(n))*A306405(n+1)`
-/

namespace A162981.P7280364789844506017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A258709 n).toNat * A306405 (n + 1)

end

end A162981.P7280364789844506017

/-! ## A162981.P16806344106541001845

`A212177(A212385(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A162981.P16806344106541001845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A212177 (A212385 n).toNat * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A162981.P16806344106541001845

/-! ## A162981.P4979301057249544248

`A025466(A214083(n))+A007318(n)`
-/

namespace A162981.P4979301057249544248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025466 (A214083 n).toNat + A007318 n

end

end A162981.P4979301057249544248

/-!
# A162983: Number of reduced words of length n in Coxeter group on 10 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162983, the canonical program `A162983.P13867951300857693869` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162983 has offset 0).

The definition of A162983 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162983.P13867951300857693869

`ogf((1+x-x^4-x^5)/(1-9x+44x^4-36x^5))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162983

/-- `ogf((1+x-x^4-x^5)/(1-9x+44x^4-36x^5))` -/
def P13867951300857693869.Spec : Prop :=
  ∀ n, P13867951300857693869.a n = A162983 n

theorem P13867951300857693869.correct : P13867951300857693869.Spec := by
  intro n
  simp only [A162983]

end A162983

/-!
# A162985: Number of Dyck paths with no UUU's and no DDD's of semilength n and having no UUDUDD's (U=(1,1), D=(1,-1)).

The programs for A162985, there is no canonical definition to state claims against.
-/

/-! ## A162985.P13253798900037960948

`A162984(∑[ceil(n/3)])`
-/

namespace A162985.P13253798900037960948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162984 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A162985.P13253798900037960948

/-! ## A162985.P10234080474641225741

`A400220(A148690(n))`
-/

namespace A162985.P10234080474641225741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400220 (A148690 n).toNat

end

end A162985.P10234080474641225741

/-! ## A162985.P731517495445349811

`A054846(A159768(n+1))`
-/

namespace A162985.P731517495445349811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A159768 (n + 1)).toNat

end

end A162985.P731517495445349811

/-! ## A162985.P12580971804745883716

`A185283(or(n, A192455(n)))`
-/

namespace A162985.P12580971804745883716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185283 (Int.lor (n : ℤ) (A192455 n)).toNat

end

end A162985.P12580971804745883716

/-! ## A162985.P239912356161494395

`A168255(A193621(n))`
-/

namespace A162985.P239912356161494395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168255 (A193621 n).toNat

end

end A162985.P239912356161494395

/-!
# A162986: Number of Dyck paths with no UUU's and no DDD's of semilength n and having k UD's starting at level 0 (i.e., hills); (0 <= k <= n; U=(1,1), D=(1,-1)).

The programs for A162986, there is no canonical definition to state claims against.
-/

/-! ## A162986.P13659254551619174119

`A216763(A186761(n))`
-/

namespace A162986.P13659254551619174119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216763 (A186761 n).toNat

end

end A162986.P13659254551619174119

/-! ## A162986.P1114417538884129373

`A105422(n)+A016389(A119502(n))`
-/

namespace A162986.P1114417538884129373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105422 n + A016389 (A119502 n).toNat

end

end A162986.P1114417538884129373

/-! ## A162986.P2000308276142021731

`A105422(n)+A055641(A089413(n))`
-/

namespace A162986.P2000308276142021731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105422 n + A055641 (A089413 n).toNat

end

end A162986.P2000308276142021731

/-! ## A162986.P8566156894272461435

`A105422(n)+A016389(A152656(n))`
-/

namespace A162986.P8566156894272461435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105422 n + A016389 (A152656 n).toNat

end

end A162986.P8566156894272461435

/-! ## A162986.P12605161402078042409

`A105422(n)+A044938(A264772(n))`
-/

namespace A162986.P12605161402078042409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105422 n + A044938 (A264772 n).toNat

end

end A162986.P12605161402078042409

/-!
# A162987: Number of reduced words of length n in Coxeter group on 11 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A162987, the canonical program `A162987.P9347373344933371724` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162987 has offset 0).

The definition of A162987 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162987.P9347373344933371724

`ogf((1+x-x^4-x^5)/(1-10x+54x^4-45x^5))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162987

/-- `ogf((1+x-x^4-x^5)/(1-10x+54x^4-45x^5))` -/
def P9347373344933371724.Spec : Prop :=
  ∀ n, P9347373344933371724.a n = A162987 n

theorem P9347373344933371724.correct : P9347373344933371724.Spec := by
  intro n
  simp only [A162987]

end A162987

/-!
# A162988: n appears A008578(n) times.

The programs for A162988, the canonical program `A162988.P14098878184306182954` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162988 has offset 1).

The definition of A162988 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162988.P14098878184306182954

`∑[char[∑[lt[∑{e}[n, #], 2]]]]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162988

/-- `∑[char[∑[lt[∑{e}[n, #], 2]]]]` -/
def P14098878184306182954.Spec : Prop :=
  ∀ n, (P14098878184306182954.a n : ℤ) = A162988 (n + 1)

theorem P14098878184306182954.correct : P14098878184306182954.Spec := by
  intro n
  simp only [A162988, Nat.add_sub_cancel]

end A162988

/-! ## A162988.P7199458826472741854

`comp[∑[lt[∑{e}[n, #], 2]]+n]-n`
-/

namespace A162988.P7199458826472741854
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < f5 j) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A162988.P7199458826472741854

namespace A162988

/-- `comp[∑[lt[∑{e}[n, #], 2]]+n]-n` -/
def P7199458826472741854.Spec : Prop :=
  ∀ n, P7199458826472741854.a n = A162988 (n + 1)

end A162988

/-! ## A162988.P10473199821671303743

`comp[∑[eq[n, ∏{d}[n, #]]]+n]-n+1`
-/

namespace A162988.P10473199821671303743
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f5 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) + 1

end

end A162988.P10473199821671303743

namespace A162988

/-- `comp[∑[eq[n, ∏{d}[n, #]]]+n]-n+1` -/
def P10473199821671303743.Spec : Prop :=
  ∀ n, P10473199821671303743.a n = A162988 (n + 1)

end A162988

/-! ## A162988.P18023778045525421216

`fp[∑[A158611(n+1)]]`
-/

namespace A162988.P18023778045525421216
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A162988.P18023778045525421216

namespace A162988

/-- `fp[∑[A158611(n+1)]]` -/
def P18023778045525421216.Spec : Prop :=
  ∀ n, (P18023778045525421216.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P3244537606355079079

`fp[A007504(n)+1]+1`
-/

namespace A162988.P3244537606355079079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A162988.P3244537606355079079

namespace A162988

/-- `fp[A007504(n)+1]+1` -/
def P3244537606355079079.Spec : Prop :=
  ∀ n, (P3244537606355079079.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P2607144291332736925

`fp[A014284(n+1)]+1`
-/

namespace A162988.P2607144291332736925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A162988.P2607144291332736925

namespace A162988

/-- `fp[A014284(n+1)]+1` -/
def P2607144291332736925.Spec : Prop :=
  ∀ n, (P2607144291332736925.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P975108467784661109

`fp[A175965(n+1)-1]`
-/

namespace A162988.P975108467784661109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175965 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A162988.P975108467784661109

namespace A162988

/-- `fp[A175965(n+1)-1]` -/
def P975108467784661109.Spec : Prop :=
  ∀ n, (P975108467784661109.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P14629427579233979121

`∑[char[∑[A158611(1+n)]]]`
-/

namespace A162988.P14629427579233979121
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162988.P14629427579233979121

namespace A162988

/-- `∑[char[∑[A158611(1+n)]]]` -/
def P14629427579233979121.Spec : Prop :=
  ∀ n, (P14629427579233979121.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P4833501716649578403

`a(n-A037125(n))+1` with `a(0)=1`
-/

namespace A162988.P4833501716649578403
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - A037125 n).toNat + 1

end

end A162988.P4833501716649578403

namespace A162988

/-- `a(n-A037125(n))+1` -/
def P4833501716649578403.Spec : Prop :=
  ∀ n, (P4833501716649578403.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P2173422688236094895

`∑[char[∑[comp[A018252(n+2)]]]]`
-/

namespace A162988.P2173422688236094895
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ (x : ℤ)) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162988.P2173422688236094895

namespace A162988

/-- `∑[char[∑[comp[A018252(n+2)]]]]` -/
def P2173422688236094895.Spec : Prop :=
  ∀ n, (P2173422688236094895.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P12283305360481181409

`fp[A036439(n+1)-1]+1`
-/

namespace A162988.P12283305360481181409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036439 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A162988.P12283305360481181409

namespace A162988

/-- `fp[A036439(n+1)-1]+1` -/
def P12283305360481181409.Spec : Prop :=
  ∀ n, (P12283305360481181409.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P3376842714419817853

`A003977(A175944(n+1))`
-/

namespace A162988.P3376842714419817853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003977 (A175944 (n + 1)).toNat

end

end A162988.P3376842714419817853

namespace A162988

/-- `A003977(A175944(n+1))` -/
def P3376842714419817853.Spec : Prop :=
  ∀ n, P3376842714419817853.a n = A162988 (n + 1)

end A162988

/-! ## A162988.P15762588178970726133

`∑[char[comp[A175969(n+1)]]]`
-/

namespace A162988.P15762588178970726133
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175969 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162988.P15762588178970726133

namespace A162988

/-- `∑[char[comp[A175969(n+1)]]]` -/
def P15762588178970726133.Spec : Prop :=
  ∀ n, (P15762588178970726133.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P3132029963298253743

`fp[fo[A366066(n)]]`
-/

namespace A162988.P3132029963298253743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366066 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = (n : ℤ)) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A162988.P3132029963298253743

namespace A162988

/-- `fp[fo[A366066(n)]]` -/
def P3132029963298253743.Spec : Prop :=
  ∀ n, (P3132029963298253743.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P17257298157225256017

`A000720(A063905(A063905(n+1)+n))`
-/

namespace A162988.P17257298157225256017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A063905 (A063905 (n + 1) + (n : ℤ)).toNat).toNat

end

end A162988.P17257298157225256017

namespace A162988

/-- `A000720(A063905(A063905(n+1)+n))` -/
def P17257298157225256017.Spec : Prop :=
  ∀ n, P17257298157225256017.a n = A162988 (n + 1)

end A162988

/-! ## A162988.P15285359329960722698

`A083375(A000040(A083375(n+1))+n)`
-/

namespace A162988.P15285359329960722698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083375 (A000040 (A083375 (n + 1)).toNat + (n : ℤ)).toNat

end

end A162988.P15285359329960722698

namespace A162988

/-- `A083375(A000040(A083375(n+1))+n)` -/
def P15285359329960722698.Spec : Prop :=
  ∀ n, P15285359329960722698.a n = A162988 (n + 1)

end A162988

/-! ## A162988.P13845377730042465342

`floor(log2(A345297(n+1)))+1`
-/

namespace A162988.P13845377730042465342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A345297 (n + 1)).toNat + 1

end

end A162988.P13845377730042465342

namespace A162988

/-- `floor(log2(A345297(n+1)))+1` -/
def P13845377730042465342.Spec : Prop :=
  ∀ n, (P13845377730042465342.a n : ℤ) = A162988 (n + 1)

end A162988

/-! ## A162988.P8860289646327138964

`∑[A001222(A178623(n))]+1`
-/

namespace A162988.P8860289646327138964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A178623 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A162988.P8860289646327138964

namespace A162988

/-- `∑[A001222(A178623(n))]+1` -/
def P8860289646327138964.Spec : Prop :=
  ∀ n, P8860289646327138964.a n = A162988 (n + 1)

end A162988

/-!
# A162989: Lesser of twin primes p such that none of p-1, p+1 and p+3 are cubefree.

The programs for A162989, there is no canonical definition to state claims against.
-/

/-! ## A162989.P10132721150208420928

`A162874(Δ[n²])`
-/

namespace A162989.P10132721150208420928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162874 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A162989.P10132721150208420928

/-! ## A162989.P54568120567229336

`A162874(2*(n+1))-2`
-/

namespace A162989.P54568120567229336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162874 (2 * (n + 1)) - 2

end

end A162989.P54568120567229336

/-! ## A162989.P4774490696553152597

`record[(-1)^n*A162874(n+1)]`
-/

namespace A162989.P4774490696553152597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A162874 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162989.P4774490696553152597

/-! ## A162989.P5509237474010087263

`record[A162874((n+1)/2^val(n+1, 2))]`
-/

namespace A162989.P5509237474010087263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162874 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162989.P5509237474010087263

/-!
# A162990: Triangle of polynomial coefficients related to 3F2([1,n+1,n+1],[n+2,n+2],z).

The programs for A162990, the canonical program `A162990.P3284142617720367047` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162990 has offset 1).

The definition of A162990 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162990.P3284142617720367047

`((row(n)+2)!/(col(n)+1))²`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162990

/-- `((row(n)+2)!/(col(n)+1))²` -/
def P3284142617720367047.Spec : Prop :=
  ∀ n, P3284142617720367047.a n = (A162990 (n + 1) : ℚ)

end A162990

/-! ## A162990.P8092638820851618699

`A094310(comp[∑[n]])²`
-/

namespace A162990.P8092638820851618699
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 2

end

end A162990.P8092638820851618699

namespace A162990

/-- `A094310(comp[∑[n]])²` -/
def P8092638820851618699.Spec : Prop :=
  ∀ n, P8092638820851618699.a n = A162990 (n + 1)

end A162990

/-! ## A162990.P6444744718066422716

`((comp[∑[n]]-n)!/A002260(n+1))²`
-/

namespace A162990.P6444744718066422716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat : ℚ) / (A002260 (n + 1) : ℚ)) ^ 2

end

end A162990.P6444744718066422716

namespace A162990

/-- `((comp[∑[n]]-n)!/A002260(n+1))²` -/
def P6444744718066422716.Spec : Prop :=
  ∀ n, P6444744718066422716.a n = (A162990 (n + 1) : ℚ)

end A162990

/-! ## A162990.P14905873307980666676

`(∏[round(sqrt(2*n))*char[∑[n]]+1]/(1-C(∑[char[∑[n]]], 2)+n))²*A140978(n+1)`
-/

namespace A162990.P14905873307980666676
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) * ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + 1

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ) + (n : ℤ) : ℚ)) ^ 2 * (A140978 (n + 1) : ℚ)

end

end A162990.P14905873307980666676

namespace A162990

/-- `(∏[round(sqrt(2*n))*char[∑[n]]+1]/(1-C(∑[char[∑[n]]], 2)+n))²*A140978(n+1)` -/
def P14905873307980666676.Spec : Prop :=
  ∀ n, P14905873307980666676.a n = (A162990 (n + 1) : ℚ)

end A162990

/-! ## A162990.P15423079187994431436

`A094310(A014132(n+1))^2`
-/

namespace A162990.P15423079187994431436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094310 (A014132 (n + 1)).toNat ^ 2

end

end A162990.P15423079187994431436

namespace A162990

/-- `A094310(A014132(n+1))^2` -/
def P15423079187994431436.Spec : Prop :=
  ∀ n, P15423079187994431436.a n = A162990 (n + 1)

end A162990

/-! ## A162990.P4981571869874440516

`(A156047(n+1)-A058298(n+2))²`
-/

namespace A162990.P4981571869874440516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A156047 (n + 1) - A058298 (n + 2)) ^ 2

end

end A162990.P4981571869874440516

namespace A162990

/-- `(A156047(n+1)-A058298(n+2))²` -/
def P4981571869874440516.Spec : Prop :=
  ∀ n, P4981571869874440516.a n = A162990 (n + 1)

end A162990

/-!
# A162991: The first right hand column of triangle A162990.

The programs for A162991, the canonical program `A162991.P1110863836861765821` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162991 has offset 1).

The definition of A162991 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162991.P1348733317387460036

`((n+2)!/(n+1))²`
-/

namespace A162991.P1348733317387460036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 2) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A162991.P1348733317387460036

namespace A162991

/-- `((n+2)!/(n+1))²` -/
def P1348733317387460036.Spec : Prop :=
  ∀ n, P1348733317387460036.a n = (A162991 (n + 1) : ℚ)

end A162991

/-! ## A162991.P1110863836861765821

`A001048(n+1)²`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162991

/-- `A001048(n+1)²` -/
def P1110863836861765821.Spec : Prop :=
  ∀ n, P1110863836861765821.a n = A162991 (n + 1)

theorem P1110863836861765821.correct : P1110863836861765821.Spec := by
  intro n
  simp only [A162991, Nat.add_sub_cancel]

end A162991

/-! ## A162991.P17676722393708000416

`((2+n)*n!)²`
-/

namespace A162991.P17676722393708000416
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((2 + n) * Nat.factorial n) ^ 2

end

end A162991.P17676722393708000416

namespace A162991

/-- `((2+n)*n!)²` -/
def P17676722393708000416.Spec : Prop :=
  ∀ n, (P17676722393708000416.a n : ℤ) = A162991 (n + 1)

end A162991

/-! ## A162991.P16920486556689544013

`((2+n)*n!)^2`
-/

namespace A162991.P16920486556689544013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((2 + n) * Nat.factorial n) ^ 2

end

end A162991.P16920486556689544013

namespace A162991

/-- `((2+n)*n!)^2` -/
def P16920486556689544013.Spec : Prop :=
  ∀ n, (P16920486556689544013.a n : ℤ) = A162991 (n + 1)

end A162991

/-! ## A162991.P12921150092825955766

`((1+n)!+n!)²`
-/

namespace A162991.P12921150092825955766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) + Nat.factorial n) ^ 2

end

end A162991.P12921150092825955766

namespace A162991

/-- `((1+n)!+n!)²` -/
def P12921150092825955766.Spec : Prop :=
  ∀ n, (P12921150092825955766.a n : ℤ) = A162991 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12921150092825955766.correct : P12921150092825955766.Spec := by
  intro n
  simp only [A162991, Nat.add_sub_cancel, A162991.P12921150092825955766.a, A162991.P1110863836861765821.a, A001048, A001048.P17874306345601623766.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162991

/-!
# A162992: The second right hand column of triangle A162990.

The programs for A162992, the canonical program `A162992.P10277957367179409929` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162992 has offset 2).

The definition of A162992 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162992.P10277957367179409929

`((n+3)!/(n+1))²`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162992

/-- `((n+3)!/(n+1))²` -/
def P10277957367179409929.Spec : Prop :=
  ∀ n, P10277957367179409929.a n = (A162992 (n + 2) : ℚ)

end A162992

/-! ## A162992.P7429101353283004776

`A052747(n+3)²`
-/

namespace A162992.P7429101353283004776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052747 (n + 3) ^ 2

end

end A162992.P7429101353283004776

namespace A162992

/-- `A052747(n+3)²` -/
def P7429101353283004776.Spec : Prop :=
  ∀ n, P7429101353283004776.a n = A162992 (n + 2)

end A162992

/-! ## A162992.P964532070991538612

`((n+3)!/(n+1))^2`
-/

namespace A162992.P964532070991538612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 3) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A162992.P964532070991538612

namespace A162992

/-- `((n+3)!/(n+1))^2` -/
def P964532070991538612.Spec : Prop :=
  ∀ n, P964532070991538612.a n = (A162992 (n + 2) : ℚ)

end A162992

/-! ## A162992.P13252555591996915275

`(2/(n+1)*∏[n+3])²`
-/

namespace A162992.P13252555591996915275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 / (n + 1 : ℚ) * ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)) ^ 2

end

end A162992.P13252555591996915275

namespace A162992

/-- `(2/(n+1)*∏[n+3])²` -/
def P13252555591996915275.Spec : Prop :=
  ∀ n, P13252555591996915275.a n = (A162992 (n + 2) : ℚ)

end A162992

/-! ## A162992.P5088214192515507507

`((n+2)*(n+3))²*n!²`
-/

namespace A162992.P5088214192515507507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (n + 3)) ^ 2 * Nat.factorial n ^ 2

end

end A162992.P5088214192515507507

namespace A162992

/-- `((n+2)*(n+3))²*n!²` -/
def P5088214192515507507.Spec : Prop :=
  ∀ n, (P5088214192515507507.a n : ℤ) = A162992 (n + 2)

end A162992

/-!
# A162993: The second left hand column of triangle A162990.

The programs for A162993, the canonical program `A162993.P3473054239230815582` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162993 has offset 2).

The definition of A162993 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162993.P18377936928996759675

`((n+3)!/2)²`
-/

namespace A162993.P18377936928996759675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 3) : ℚ) / 2) ^ 2

end

end A162993.P18377936928996759675

namespace A162993

/-- `((n+3)!/2)²` -/
def P18377936928996759675.Spec : Prop :=
  ∀ n, P18377936928996759675.a n = (A162993 (n + 2) : ℚ)

end A162993

/-! ## A162993.P3473054239230815582

`A001710(n+3)²`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162993

/-- `A001710(n+3)²` -/
def P3473054239230815582.Spec : Prop :=
  ∀ n, P3473054239230815582.a n = A162993 (n + 2)

theorem P3473054239230815582.correct : P3473054239230815582.Spec := by
  intro n
  simp only [A162993, Nat.add_sub_cancel]

end A162993

/-! ## A162993.P8935674061920157169

`∏[(3+n)²]`
-/

namespace A162993.P8935674061920157169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 + n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A162993.P8935674061920157169

namespace A162993

/-- `∏[(3+n)²]` -/
def P8935674061920157169.Spec : Prop :=
  ∀ n, (P8935674061920157169.a n : ℤ) = A162993 (n + 2)

end A162993

/-! ## A162993.P5673851581108478842

`((3+n)!/2)^2`
-/

namespace A162993.P5673851581108478842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (3 + n) : ℚ) / 2) ^ 2

end

end A162993.P5673851581108478842

namespace A162993

/-- `((3+n)!/2)^2` -/
def P5673851581108478842.Spec : Prop :=
  ∀ n, P5673851581108478842.a n = (A162993 (n + 2) : ℚ)

end A162993

/-! ## A162993.P3088662481116283749

`∏[2-xor(n, -1)]²`
-/

namespace A162993.P3088662481116283749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A162993.P3088662481116283749

namespace A162993

/-- `∏[2-xor(n, -1)]²` -/
def P3088662481116283749.Spec : Prop :=
  ∀ n, P3088662481116283749.a n = A162993 (n + 2)

end A162993

/-!
# A162994: The third left hand column of triangle A162990.

The programs for A162994, the canonical program `A162994.P1141293001052040260` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162994 has offset 3).

The definition of A162994 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162994.P18318316543635325334

`((n+4)!/3)²`
-/

namespace A162994.P18318316543635325334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 4) : ℚ) / 3) ^ 2

end

end A162994.P18318316543635325334

namespace A162994

/-- `((n+4)!/3)²` -/
def P18318316543635325334.Spec : Prop :=
  ∀ n, P18318316543635325334.a n = (A162994 (n + 3) : ℚ)

end A162994

/-! ## A162994.P1141293001052040260

`A002301(n+4)²`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162994

/-- `A002301(n+4)²` -/
def P1141293001052040260.Spec : Prop :=
  ∀ n, P1141293001052040260.a n = A162994 (n + 3)

theorem P1141293001052040260.correct : P1141293001052040260.Spec := by
  intro n
  simp only [A162994, Nat.add_sub_cancel]

end A162994

/-! ## A162994.P9663712144106320986

`(2*∏[n+4])²`
-/

namespace A162994.P9663712144106320986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (∏ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A162994.P9663712144106320986

namespace A162994

/-- `(2*∏[n+4])²` -/
def P9663712144106320986.Spec : Prop :=
  ∀ n, (P9663712144106320986.a n : ℤ) = A162994 (n + 3)

end A162994

/-! ## A162994.P3283030999457040239

`4*∏[record[(4-n)²]]`
-/

namespace A162994.P3283030999457040239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A162994.P3283030999457040239

namespace A162994

/-- `4*∏[record[(4-n)²]]` -/
def P3283030999457040239.Spec : Prop :=
  ∀ n, P3283030999457040239.a n = A162994 (n + 3)

end A162994

/-! ## A162994.P11268593491819648873

`∏[a(n-1)+1]²` with `a(0)=8, a(1)=5`
-/

namespace A162994.P11268593491819648873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 5] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A162994.P11268593491819648873

namespace A162994

/-- `∏[a(n-1)+1]²` -/
def P11268593491819648873.Spec : Prop :=
  ∀ n, (P11268593491819648873.a n : ℤ) = A162994 (n + 3)

end A162994

/-!
# A162995: A scaled version of triangle A162990.

The programs for A162995, the canonical program `A162995.P17798723464391032622` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162995 has offset 1).

The definition of A162995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162995.P17798723464391032622

`(row(n)+2)!/(col(n)+2)!`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162995

/-- `(row(n)+2)!/(col(n)+2)!` -/
def P17798723464391032622.Spec : Prop :=
  ∀ n, P17798723464391032622.a n = (A162995 (n + 1) : ℚ)

end A162995

/-! ## A162995.P1146525546808241658

`T(T(n-1,k+1), T(n-1,k))+(row(n)+2)*T(n-1,k)` with `a(0)=1`
-/

namespace A162995.P1146525546808241658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + (SequenceMachineLib.triRow n + 2) * SequenceMachineLib.triUp a n

end

end A162995.P1146525546808241658

namespace A162995

/-- `T(T(n-1,k+1), T(n-1,k))+(row(n)+2)*T(n-1,k)` -/
def P1146525546808241658.Spec : Prop :=
  ∀ n, (P1146525546808241658.a n : ℤ) = A162995 (n + 1)

end A162995

/-! ## A162995.P1817494127577896383

`T(n-1,k-1)+T(n-1,k)+(row(n)+1)*(T(n-1,k)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A162995.P1817494127577896383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n + 1 : ℤ) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n)

end

end A162995.P1817494127577896383

namespace A162995

/-- `T(n-1,k-1)+T(n-1,k)+(row(n)+1)*(T(n-1,k)-T(n-2,k-1))` -/
def P1817494127577896383.Spec : Prop :=
  ∀ n, P1817494127577896383.a n = A162995 (n + 1)

end A162995

/-! ## A162995.P11550004175982164332

`T(T(n-1,k), T(n-1,k-1)-1)+(row(n)+2)*T(n-1,k)` with `a(0)=1`
-/

namespace A162995.P11550004175982164332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) - 1) + (SequenceMachineLib.triRow n + 2) * SequenceMachineLib.triUp a n

end

end A162995.P11550004175982164332

namespace A162995

/-- `T(T(n-1,k), T(n-1,k-1)-1)+(row(n)+2)*T(n-1,k)` -/
def P11550004175982164332.Spec : Prop :=
  ∀ n, (P11550004175982164332.a n : ℤ) = A162995 (n + 1)

end A162995

/-! ## A162995.P17902938707669782572

`T(T(n-1,k), 2*T(n-1,k))+(row(n)+2)*T(n-1,k)` with `a(0)=1`
-/

namespace A162995.P17902938707669782572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) + (SequenceMachineLib.triRow n + 2) * SequenceMachineLib.triUp a n

end

end A162995.P17902938707669782572

namespace A162995

/-- `T(T(n-1,k), 2*T(n-1,k))+(row(n)+2)*T(n-1,k)` -/
def P17902938707669782572.Spec : Prop :=
  ∀ n, (P17902938707669782572.a n : ℤ) = A162995 (n + 1)

end A162995

/-! ## A162995.P731961127352339479

`A181511(A099375(n)+1+n)`
-/

namespace A162995.P731961127352339479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181511 (A099375 n + 1 + (n : ℤ)).toNat

end

end A162995.P731961127352339479

namespace A162995

/-- `A181511(A099375(n)+1+n)` -/
def P731961127352339479.Spec : Prop :=
  ∀ n, P731961127352339479.a n = A162995 (n + 1)

end A162995

/-! ## A162995.P18332654783584411637

`A104712(n+2)*A119502(n)`
-/

namespace A162995.P18332654783584411637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104712 (n + 2) * A119502 n

end

end A162995.P18332654783584411637

namespace A162995

/-- `A104712(n+2)*A119502(n)` -/
def P18332654783584411637.Spec : Prop :=
  ∀ n, P18332654783584411637.a n = A162995 (n + 1)

end A162995

/-! ## A162995.P4985399532358805642

`A008279(A003057(n+2)²-(n+1))`
-/

namespace A162995.P4985399532358805642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008279 (A003057 (n + 2) ^ 2 - (n + 1 : ℤ)).toNat

end

end A162995.P4985399532358805642

namespace A162995

/-- `A008279(A003057(n+2)²-(n+1))` -/
def P4985399532358805642.Spec : Prop :=
  ∀ n, P4985399532358805642.a n = A162995 (n + 1)

end A162995

/-! ## A162995.P6311907795757956950

`A173333(∑[char[∑[n]]+1]+1)`
-/

namespace A162995.P6311907795757956950
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173333 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A162995.P6311907795757956950

namespace A162995

/-- `A173333(∑[char[∑[n]]+1]+1)` -/
def P6311907795757956950.Spec : Prop :=
  ∀ n, P6311907795757956950.a n = A162995 (n + 1)

end A162995

/-! ## A162995.P2691289275418428128

`A094587(lt[1, A002262(n)])`
-/

namespace A162995.P2691289275418428128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A162995.P2691289275418428128

namespace A162995

/-- `A094587(lt[1, A002262(n)])` -/
def P2691289275418428128.Spec : Prop :=
  ∀ n, P2691289275418428128.a n = A162995 (n + 1)

end A162995

/-!
# A162996: a(n) = Round(kn * (log(kn)+1)), with k = 2.216 as an approximation of R_n = n-th Ramanujan prime A104272(n) and Abs(a(n)-R_n) < 2 * Sqrt(a(n)) for n in [1..1000].

The programs for A162996, there is no canonical definition to state claims against.
-/

/-! ## A162996.P2362333947982599261

`A163160(n+1)+A104272(n+1)`
-/

namespace A162996.P2362333947982599261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163160 (n + 1) + A104272 (n + 1)

end

end A162996.P2362333947982599261

/-! ## A162996.P16069180360509881971

`A163160(n+1)+A034694(A084139(n))`
-/

namespace A162996.P16069180360509881971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163160 (n + 1) + A034694 (A084139 n).toNat

end

end A162996.P16069180360509881971

/-! ## A162996.P13242147217390672626

`A163160(1+n)+A047268(A084140(n+1))`
-/

namespace A162996.P13242147217390672626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163160 (1 + n) + A047268 (A084140 (n + 1)).toNat

end

end A162996.P13242147217390672626

/-! ## A162996.P11094859735182440151

`A163160(n+1)+A000040(A179196(n+1))`
-/

namespace A162996.P11094859735182440151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163160 (n + 1) + A000040 (A179196 (n + 1)).toNat

end

end A162996.P11094859735182440151

/-! ## A162996.P16185803331474023248

`A163160(n+1)+A151799(A168425(n+1))`
-/

namespace A162996.P16185803331474023248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163160 (n + 1) + A151799 (A168425 (n + 1)).toNat

end

end A162996.P16185803331474023248

/-! ## A162996.P12050856808180128672

`A031215(n+1)+A233739(n+1)+A163160(n+1)`
-/

namespace A162996.P12050856808180128672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1) + (A233739 (n + 1) + A163160 (n + 1))

end

end A162996.P12050856808180128672

/-! ## A162996.P11302346569681639558

`A080359(n+1)+A194217(n+1)+A163160(n+1)`
-/

namespace A162996.P11302346569681639558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080359 (n + 1) + (A194217 (n + 1) + A163160 (n + 1))

end

end A162996.P11302346569681639558

/-! ## A162996.P6129905335396110428

`A163160(n+1)+A194184(n+1)+A193507(n+1)`
-/

namespace A162996.P6129905335396110428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163160 (n + 1) + (A194184 (n + 1) + A193507 (n + 1))

end

end A162996.P6129905335396110428

/-!
# A162998: Antidiagonal sums of array A162997.

The programs for A162998, there is no canonical definition to state claims against.
-/

/-! ## A162998.P3516747571365332388

`A094957(n+2)-1`
-/

namespace A162998.P3516747571365332388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094957 (n + 2) - 1

end

end A162998.P3516747571365332388

/-! ## A162998.P14250226384877922184

`Δ[A179944(n)]-1`
-/

namespace A162998.P14250226384877922184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179944 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A162998.P14250226384877922184

/-! ## A162998.P7850268457811803701

`Δ[A179944(n)+A022996(n)]`
-/

namespace A162998.P7850268457811803701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179944 n + A022996 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162998.P7850268457811803701

/-! ## A162998.P13224904423897622654

`A179944(n+1)-(A179944(n)+1)`
-/

namespace A162998.P13224904423897622654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179944 (n + 1) - (A179944 n + 1)

end

end A162998.P13224904423897622654

/-! ## A162998.P17243873468134429087

`∑[abs(Δ[A094957(n+1)])]`
-/

namespace A162998.P17243873468134429087
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094957 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162998.P17243873468134429087

/-!
# A162999: Positions of primes in A119509.

The programs for A162999, there is no canonical definition to state claims against.
-/

/-! ## A162999.P2088360865946291953

`eq[1, A001065(A119509(n+1))]+1`
-/

namespace A162999.P2088360865946291953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A119509 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162999.P2088360865946291953

/-! ## A162999.P15418308763925256700

`eq[2, A000005(A119509(1+n))]+1`
-/

namespace A162999.P15418308763925256700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A119509 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162999.P15418308763925256700

/-! ## A162999.P2985462854976152986

`record[A004277(n+1)/A000005(A119509(n+1))]`
-/

namespace A162999.P2985462854976152986
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004277 (n + 1) : ℚ) / (A000005 (A119509 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162999.P2985462854976152986

/-! ## A162999.P10775261046491470353

`record[A317440(n+1)/A000005(A119509(n+1))]`
-/

namespace A162999.P10775261046491470353
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317440 (n + 1) : ℚ) / (A000005 (A119509 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162999.P10775261046491470353

/-! ## A162999.P9550852158281670025

`2*record[A000027(n+1)/A000005(A119509(n+1))]`
-/

namespace A162999.P9550852158281670025
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A000005 (A119509 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162999.P9550852158281670025

