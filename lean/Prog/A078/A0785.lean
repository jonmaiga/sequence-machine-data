import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C027
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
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
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C002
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
# A078500: Primes occurring only twice in a decade.

The programs for A078500, there is no canonical definition to state claims against.
-/

/-! ## A078500.P11974249297638621131

`p?[A050653(n+1)+1]`
-/

namespace A078500.P11974249297638621131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050653 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078500.P11974249297638621131

/-! ## A078500.P5078294819127119029

`p?[eq[2, A048853(n+1)]+2]`
-/

namespace A078500.P5078294819127119029
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048853 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A078500.P5078294819127119029

/-! ## A078500.P7594215177630902347

`p?[A004442(A050653(n+1))]`
-/

namespace A078500.P7594215177630902347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A050653 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078500.P7594215177630902347

/-! ## A078500.P14586254874486225678

`record[A058977(A050653(n+2))]`
-/

namespace A078500.P14586254874486225678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058977 (A050653 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A078500.P14586254874486225678

/-! ## A078500.P6970949044720199042

`eq[A038800(A059995(n)), A327859(n)]`
-/

namespace A078500.P6970949044720199042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 (A059995 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327859 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A078500.P6970949044720199042

/-!
# A078501: a(n) = Sum_{k=1..n^2} A078446(k).

The programs for A078501, the canonical program `A078501.P13327263290977968074` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078501 has offset 1).

The definition of A078501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078501.P13327263290977968074

`2*(n-1)*2^(n+1)+(n+1)*(n+2)/2+4`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078501

/-- `2*(n-1)*2^(n+1)+(n+1)*(n+2)/2+4` -/
def P13327263290977968074.Spec : Prop :=
  ∀ n, P13327263290977968074.a n = (A078501 (n + 1) : ℚ)

end A078501

/-! ## A078501.P7595512209294907838

`ogf((1-4x^2+4x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))`
-/

namespace A078501.P7595512209294907838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, 4] [1, -7, 19, -25, 16, -4] n

end

end A078501.P7595512209294907838

namespace A078501

/-- `ogf((1-4x^2+4x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))` -/
def P7595512209294907838.Spec : Prop :=
  ∀ n, P7595512209294907838.a n = A078501 (n + 1)

end A078501

/-! ## A078501.P4759836523991505804

`∑{#}[(n+1)²-1, A078446(#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A078501.P4759836523991505804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A078446 (k + 1)

end

end A078501.P4759836523991505804

namespace A078501

/-- `∑{#}[(n+1)²-1, A078446(#+1)]` -/
def P4759836523991505804.Spec : Prop :=
  ∀ n, P4759836523991505804.a n = A078501 (n + 1)

end A078501

/-! ## A078501.P5979126784913488281

`∑[or(2^(n+1)*n, n+1)]`
-/

namespace A078501.P5979126784913488281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 ^ (n + 1) * n) (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078501.P5979126784913488281

namespace A078501

/-- `∑[or(2^(n+1)*n, n+1)]` -/
def P5979126784913488281.Spec : Prop :=
  ∀ n, (P5979126784913488281.a n : ℤ) = A078501 (n + 1)

end A078501

/-! ## A078501.P4410039722172618370

`∑[xor(1+n, 2^(n+1)*n)]`
-/

namespace A078501.P4410039722172618370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + n) (2 ^ (n + 1) * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078501.P4410039722172618370

namespace A078501

/-- `∑[xor(1+n, 2^(n+1)*n)]` -/
def P4410039722172618370.Spec : Prop :=
  ∀ n, (P4410039722172618370.a n : ℤ) = A078501 (n + 1)

end A078501

/-! ## A078501.P12792335156212709073

`a(n-1)+n*2^(n+1)+n+1` with `a(0)=1`
-/

namespace A078501.P12792335156212709073
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + n * 2 ^ (n + 1) + (n + 1)

end

end A078501.P12792335156212709073

namespace A078501

/-- `a(n-1)+n*2^(n+1)+n+1` -/
def P12792335156212709073.Spec : Prop :=
  ∀ n, (P12792335156212709073.a n : ℤ) = A078501 (n + 1)

end A078501

/-! ## A078501.P2259862236249815102

`∑[A000337(n+1)+n]`
-/

namespace A078501.P2259862236249815102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078501.P2259862236249815102

namespace A078501

/-- `∑[A000337(n+1)+n]` -/
def P2259862236249815102.Spec : Prop :=
  ∀ n, P2259862236249815102.a n = A078501 (n + 1)

end A078501

/-! ## A078501.P499706657330779939

`∑[A058922(n+1)+n+1]`
-/

namespace A078501.P499706657330779939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058922 (n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078501.P499706657330779939

namespace A078501

/-- `∑[A058922(n+1)+n+1]` -/
def P499706657330779939.Spec : Prop :=
  ∀ n, P499706657330779939.a n = A078501 (n + 1)

end A078501

/-! ## A078501.P13856734188692098144

`∑[n+1-A159964(n+1)]`
-/

namespace A078501.P13856734188692098144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A159964 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078501.P13856734188692098144

namespace A078501

/-- `∑[n+1-A159964(n+1)]` -/
def P13856734188692098144.Spec : Prop :=
  ∀ n, P13856734188692098144.a n = A078501 (n + 1)

end A078501

/-! ## A078501.P15850673939894933080

`record[A213747(n+1)+n]`
-/

namespace A078501.P15850673939894933080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213747 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A078501.P15850673939894933080

namespace A078501

/-- `record[A213747(n+1)+n]` -/
def P15850673939894933080.Spec : Prop :=
  ∀ n, P15850673939894933080.a n = A078501 (n + 1)

end A078501

/-!
# A078502: a(n) = smallest positive integer N such that (N - k)/k is prime for k = 1, 2, ..., n.

The programs for A078502, there is no canonical definition to state claims against.
-/

/-! ## A078502.P3505972901752133782

`A093554(n+1)+1`
-/

namespace A078502.P3505972901752133782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093554 (n + 1) + 1

end

end A078502.P3505972901752133782

/-!
# A078503: a(n) = binomial(phi(n+1),phi(n)).

The programs for A078503, the canonical program `A078503.P6728853364117657059` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078503 has offset 1).

The definition of A078503 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(A000010(n+2), A000010(n+1))` (program `A078503.P6728853364117657059`, by `A078503.P6728853364117657059.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A078503.P6728853364117657059

`C(A000010(n+2), A000010(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A078503

/-- `C(A000010(n+2), A000010(n+1))` -/
def P6728853364117657059.Spec : Prop :=
  ∀ n, (P6728853364117657059.a n : ℤ) = A078503 (n + 1)

theorem P6728853364117657059.correct : P6728853364117657059.Spec := by
  intro n
  simp only [A078503, Nat.add_sub_cancel]

end A078503

/-! ## A078503.P5948582634614586975

`C(A000010(n+2), Δ[A002088(n)])`
-/

namespace A078503.P5948582634614586975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000010 (n + 2)).toNat (f1 (n + 1) - f1 n).toNat

end

end A078503.P5948582634614586975

namespace A078503

/-- `C(A000010(n+2), Δ[A002088(n)])` -/
def P5948582634614586975.Spec : Prop :=
  ∀ n, (P5948582634614586975.a n : ℤ) = A078503 (n + 1)

end A078503

/-! ## A078503.P12512011366104396021

`C(A000010(n+2), Δ[A005728(n)])`
-/

namespace A078503.P12512011366104396021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000010 (n + 2)).toNat (f1 (n + 1) - f1 n).toNat

end

end A078503.P12512011366104396021

namespace A078503

/-- `C(A000010(n+2), Δ[A005728(n)])` -/
def P12512011366104396021.Spec : Prop :=
  ∀ n, (P12512011366104396021.a n : ℤ) = A078503 (n + 1)

end A078503

/-! ## A078503.P197899910060969141

`C(A225530(n+2), Δ[A002088(n)])`
-/

namespace A078503.P197899910060969141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A225530 (n + 2)).toNat (f1 (n + 1) - f1 n).toNat

end

end A078503.P197899910060969141

namespace A078503

/-- `C(A225530(n+2), Δ[A002088(n)])` -/
def P197899910060969141.Spec : Prop :=
  ∀ n, (P197899910060969141.a n : ℤ) = A078503 (n + 1)

end A078503

/-! ## A078503.P3173553181737519637

`C(A349137(A026741(2*n+3)), A109606(n+1)+1)`
-/

namespace A078503.P3173553181737519637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A349137 (A026741 (2 * n + 3)).toNat).toNat (A109606 (n + 1) + 1).toNat

end

end A078503.P3173553181737519637

namespace A078503

/-- `C(A349137(A026741(2*n+3)), A109606(n+1)+1)` -/
def P3173553181737519637.Spec : Prop :=
  ∀ n, (P3173553181737519637.a n : ℤ) = A078503 (n + 1)

end A078503

/-! ## A078503.P2127838197446641013

`C(A349137(A026741(2*n+3)), A200905(n+1)/3)`
-/

namespace A078503.P2127838197446641013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A349137 (A026741 (2 * n + 3)).toNat).toNat (SequenceMachineLib.roundAway ((A200905 (n + 1) : ℚ) / 3)).toNat

end

end A078503.P2127838197446641013

namespace A078503

/-- `C(A349137(A026741(2*n+3)), A200905(n+1)/3)` -/
def P2127838197446641013.Spec : Prop :=
  ∀ n, (P2127838197446641013.a n : ℤ) = A078503 (n + 1)

end A078503

/-!
# A078504: a(n) = binomial(sigma(n+1), sigma(n)).

The programs for A078504, the canonical program `A078504.P4254362937676510240` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078504 has offset 1).

The definition of A078504 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(A000203(n+2), A000203(n+1))` (program `A078504.P4254362937676510240`, by `A078504.P4254362937676510240.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A078504.P4254362937676510240

`C(A000203(n+2), A000203(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A078504

/-- `C(A000203(n+2), A000203(n+1))` -/
def P4254362937676510240.Spec : Prop :=
  ∀ n, (P4254362937676510240.a n : ℤ) = A078504 (n + 1)

theorem P4254362937676510240.correct : P4254362937676510240.Spec := by
  intro n
  simp only [A078504, Nat.add_sub_cancel]

end A078504

/-! ## A078504.P7339778567562742423

`C(∑{d}[n+2, #], ∑{d}[n+1, #])`
-/

namespace A078504.P7339778567562742423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), d) (∑ d ∈ Nat.divisors (f2 n), d)

end

end A078504.P7339778567562742423

namespace A078504

/-- `C(∑{d}[n+2, #], ∑{d}[n+1, #])` -/
def P7339778567562742423.Spec : Prop :=
  ∀ n, (P7339778567562742423.a n : ℤ) = A078504 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7339778567562742423.correct : P7339778567562742423.Spec := by
  sequence_tactic Tactics.offset_window_closers [A078504] [A078504.P7339778567562742423.f1, A078504.P7339778567562742423.f2, A078504.P7339778567562742423.a, A078504.P4254362937676510240.a] []

end A078504

/-! ## A078504.P4718536896667581087

`C(∑{d}[n+2, #], A000203(n+1))`
-/

namespace A078504.P4718536896667581087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), d) (A000203 (n + 1)).toNat

end

end A078504.P4718536896667581087

namespace A078504

/-- `C(∑{d}[n+2, #], A000203(n+1))` -/
def P4718536896667581087.Spec : Prop :=
  ∀ n, (P4718536896667581087.a n : ℤ) = A078504 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4718536896667581087.correct : P4718536896667581087.Spec := by
  sequence_tactic Tactics.offset_window_closers [A078504] [A078504.P4718536896667581087.f1, A078504.P4718536896667581087.a, A078504.P4254362937676510240.a] []

end A078504

/-! ## A078504.P15624822840366035642

`C(A000203(n+2), Δ[A160664(n)])`
-/

namespace A078504.P15624822840366035642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000203 (n + 2)).toNat (f1 (n + 1) - f1 n).toNat

end

end A078504.P15624822840366035642

namespace A078504

/-- `C(A000203(n+2), Δ[A160664(n)])` -/
def P15624822840366035642.Spec : Prop :=
  ∀ n, (P15624822840366035642.a n : ℤ) = A078504 (n + 1)

end A078504

/-! ## A078504.P13701913813130952413

`C(A326065(2*(n+2)), Δ[A160664(n)])`
-/

namespace A078504.P13701913813130952413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A326065 (2 * (n + 2))).toNat (f1 (n + 1) - f1 n).toNat

end

end A078504.P13701913813130952413

namespace A078504

/-- `C(A326065(2*(n+2)), Δ[A160664(n)])` -/
def P13701913813130952413.Spec : Prop :=
  ∀ n, (P13701913813130952413.a n : ℤ) = A078504 (n + 1)

end A078504

/-! ## A078504.P14670866060133203885

`C(abs(A143348(n+2)), A039653(n+1)+1)`
-/

namespace A078504.P14670866060133203885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |A143348 (n + 2)|.toNat (A039653 (n + 1) + 1).toNat

end

end A078504.P14670866060133203885

namespace A078504

/-- `C(abs(A143348(n+2)), A039653(n+1)+1)` -/
def P14670866060133203885.Spec : Prop :=
  ∀ n, (P14670866060133203885.a n : ℤ) = A078504 (n + 1)

end A078504

/-! ## A078504.P11775607414212945324

`C(Δ[A160664(n+1)], A039653(n+1)+1)`
-/

namespace A078504.P11775607414212945324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat (A039653 (n + 1) + 1).toNat

end

end A078504.P11775607414212945324

namespace A078504

/-- `C(Δ[A160664(n+1)], A039653(n+1)+1)` -/
def P11775607414212945324.Spec : Prop :=
  ∀ n, (P11775607414212945324.a n : ℤ) = A078504 (n + 1)

end A078504

/-! ## A078504.P2335804242379206521

`C(Δ[A024916(n+1)], A239050(n+1)/4)`
-/

namespace A078504.P2335804242379206521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024916 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat (SequenceMachineLib.roundAway ((A239050 (n + 1) : ℚ) / 4)).toNat

end

end A078504.P2335804242379206521

namespace A078504

/-- `C(Δ[A024916(n+1)], A239050(n+1)/4)` -/
def P2335804242379206521.Spec : Prop :=
  ∀ n, (P2335804242379206521.a n : ℤ) = A078504 (n + 1)

end A078504

/-!
# A078505: Possible values for smallest pseudoprime ( > n ) to base n.

The programs for A078505, there is no canonical definition to state claims against.
-/

/-! ## A078505.P105888548267341268

`lt[0, char[A007535(n+1)]]`
-/

namespace A078505.P105888548267341268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007535 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A078505.P105888548267341268

/-! ## A078505.P14211789173255623536

`eq[1, char[A007535(floor(n/2)+1)]]`
-/

namespace A078505.P14211789173255623536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007535 (⌊(n : ℚ) / 2⌋ + 1).toNat

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A078505.P14211789173255623536

/-! ## A078505.P18329261582551600319

`eq[0, (char[A007535(n+1)]-1)*A179458(n+2)]`
-/

namespace A078505.P18329261582551600319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007535 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1) * A179458 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A078505.P18329261582551600319

/-! ## A078505.P4603303744985986335

`eq[0, char[A007535(A028310(n))]-1]`
-/

namespace A078505.P4603303744985986335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007535 (A028310 n).toNat

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A078505.P4603303744985986335

/-!
# A078508: Number of primes between sqrt(n^3) and sqrt((n+1)^3).

The programs for A078508, there is no canonical definition to state claims against.
-/

/-! ## A078508.P11556064399215500243

`A003842(A014376(n))*A014306(n)`
-/

namespace A078508.P11556064399215500243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 (A014376 n).toNat * A014306 n

end

end A078508.P11556064399215500243

/-! ## A078508.P11249266900481441701

`A258045(A258076(3*n+4)+A258057(n+1))`
-/

namespace A078508.P11249266900481441701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258045 (A258076 (3 * n + 4) + A258057 (n + 1)).toNat

end

end A078508.P11249266900481441701

/-! ## A078508.P3094687171971187707

`A044941(A022319(n))+A014306(n)`
-/

namespace A078508.P3094687171971187707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044941 (A022319 n).toNat + A014306 n

end

end A078508.P3094687171971187707

/-! ## A078508.P9795744646746191574

`A096921(A116407(n))%A194848(n)`
-/

namespace A078508.P9795744646746191574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A096921 (A116407 n).toNat) (A194848 n)

end

end A078508.P9795744646746191574

/-! ## A078508.P16592779425006403603

`A014306(n)*A395751(A134546(n+1))`
-/

namespace A078508.P16592779425006403603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014306 n * A395751 (A134546 (n + 1)).toNat

end

end A078508.P16592779425006403603

/-!
# A078509: Number of permutations p of {1,2,...,n} such that p(i)-i != 1 and p(i)-i != 2 for all i.

The programs for A078509, the canonical program `A078509.P9581909679434584411` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078509 has offset 0).

The definition of A078509 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078509.P9581909679434584411

`(n-1)*a(n-1)+(n-3)*a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078509

/-- `(n-1)*a(n-1)+(n-3)*a(n-2)+a(n-3)` -/
def P9581909679434584411.Spec : Prop :=
  ∀ n, P9581909679434584411.a n = A078509 n

theorem P9581909679434584411.correct : P9581909679434584411.Spec := by
  intro n
  simp only [A078509]

end A078509

/-! ## A078509.P8659787488135524899

`A047922(∑[n-char[1]]+n)`
-/

namespace A078509.P8659787488135524899
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047922 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A078509.P8659787488135524899

namespace A078509

/-- `A047922(∑[n-char[1]]+n)` -/
def P8659787488135524899.Spec : Prop :=
  ∀ n, P8659787488135524899.a n = A078509 n

end A078509

/-! ## A078509.P4247052269392858095

`A113002(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A078509.P4247052269392858095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  A113002 (a (n - 1)).toNat

end

end A078509.P4247052269392858095

namespace A078509

/-- `A113002(a(n-1))` -/
def P4247052269392858095.Spec : Prop :=
  ∀ n, P4247052269392858095.a n = A078509 n

end A078509

/-!
# A078510: Spiro-Fibonacci numbers, a(n) = sum of two previous terms that are nearest when terms arranged in a spiral.

The programs for A078510, the canonical program `A078510.P9276633091591292466` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078510 has offset 0).

The definition of A078510 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A265359, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078510.P12131682055780762018

`a(n-1)+a(A265409(n))` with `a(0)=0, a(1)=1`
-/

namespace A078510.P12131682055780762018
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (A265409 n).toNat

end

end A078510.P12131682055780762018

namespace A078510

/-- `a(n-1)+a(A265409(n))` -/
def P12131682055780762018.Spec : Prop :=
  ∀ n, (P12131682055780762018.a n : ℤ) = A078510 n

end A078510

/-! ## A078510.P9276633091591292466

`a(n-1)+a(n-A265359(n))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A078510

/-- `a(n-1)+a(n-A265359(n))` -/
def P9276633091591292466.Spec : Prop :=
  ∀ n, (P9276633091591292466.a n : ℤ) = A078510 n

theorem P9276633091591292466.correct : P9276633091591292466.Spec := by
  intro n
  simp only [A078510]

end A078510

/-! ## A078510.P14601839803232845584

`a(n-1)+a(A248333(A248333(n)+1))` with `a(0)=0, a(1)=1`
-/

namespace A078510.P14601839803232845584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (A248333 (A248333 n + 1).toNat).toNat

end

end A078510.P14601839803232845584

namespace A078510

/-- `a(n-1)+a(A248333(A248333(n)+1))` -/
def P14601839803232845584.Spec : Prop :=
  ∀ n, (P14601839803232845584.a n : ℤ) = A078510 n

end A078510

/-! ## A078510.P15585598836141011395

`a(n-1)+a(A248333(A248333(n+1)))` with `a(0)=0, a(1)=1`
-/

namespace A078510.P15585598836141011395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (A248333 (A248333 (n + 1)).toNat).toNat

end

end A078510.P15585598836141011395

namespace A078510

/-- `a(n-1)+a(A248333(A248333(n+1)))` -/
def P15585598836141011395.Spec : Prop :=
  ∀ n, (P15585598836141011395.a n : ℤ) = A078510 n

end A078510

/-!
# A078511: Numbers k such that sopfr(k)=tau(k).

The programs for A078511, there is no canonical definition to state claims against.
-/

/-! ## A078511.P5243831277038736753

`A118336(A022106(n)+A000069(n+1))`
-/

namespace A078511.P5243831277038736753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118336 (A022106 n + A000069 (n + 1)).toNat

end

end A078511.P5243831277038736753

/-!
# A078513: a(0)=0, a(1)=1, a(n)=a(n-1)+a(n-2)+a(n-3) if a(n-1) is even, a(n)=a(n-1)+a(n-2) if a(n-1) is odd.

The programs for A078513, the canonical program `A078513.P16168855382891723473` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078513 has offset 0).

The definition of A078513 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078513.P16168855382891723473

`ogf((x+x^2+2x^3+4x^4-2x^5+2x^6)/(1-9x^4-2x^8))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078513

/-- `ogf((x+x^2+2x^3+4x^4-2x^5+2x^6)/(1-9x^4-2x^8))` -/
def P16168855382891723473.Spec : Prop :=
  ∀ n, P16168855382891723473.a n = A078513 n

theorem P16168855382891723473.correct : P16168855382891723473.Spec := by
  intro n
  simp only [A078513]

end A078513

/-! ## A078513.P8130518139181758323

`A004525(n)+A004524(A113863(n))`
-/

namespace A078513.P8130518139181758323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n + A004524 (A113863 n).toNat

end

end A078513.P8130518139181758323

namespace A078513

/-- `A004525(n)+A004524(A113863(n))` -/
def P8130518139181758323.Spec : Prop :=
  ∀ n, P8130518139181758323.a n = A078513 n

end A078513

/-! ## A078513.P18013158629966023118

`A214526(∑[A003724(n+1)])`
-/

namespace A078513.P18013158629966023118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003724 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214526 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A078513.P18013158629966023118

namespace A078513

/-- `A214526(∑[A003724(n+1)])` -/
def P18013158629966023118.Spec : Prop :=
  ∀ n, P18013158629966023118.a n = A078513 n

end A078513

/-! ## A078513.P4945553108631212744

`A012265(record[col(A072762(n+1))])`
-/

namespace A078513.P4945553108631212744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A072762 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A078513.P4945553108631212744

namespace A078513

/-- `A012265(record[col(A072762(n+1))])` -/
def P4945553108631212744.Spec : Prop :=
  ∀ n, P4945553108631212744.a n = A078513 n

end A078513

/-! ## A078513.P7315309496698166482

`A002262(A163547(n)+A003422(n))`
-/

namespace A078513.P7315309496698166482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A163547 n + A003422 n).toNat

end

end A078513.P7315309496698166482

namespace A078513

/-- `A002262(A163547(n)+A003422(n))` -/
def P7315309496698166482.Spec : Prop :=
  ∀ n, P7315309496698166482.a n = A078513 n

end A078513

/-!
# A078514: Numbers k such that the smallest prime dividing k is the largest exponent in the factorization of k.

The programs for A078514, the canonical program `A078514.P11109709649112811169` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078514 has offset 1).

The definition of A078514 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8391 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A078514.P11109709649112811169

`eq[A020639(n+1), A051903(n+1)]+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A078514

/-- `eq[A020639(n+1), A051903(n+1)]+1` -/
def P11109709649112811169.Spec : Prop :=
  ∀ n, (P11109709649112811169.a n : ℤ) = A078514 (n + 1)

theorem P11109709649112811169.correct : P11109709649112811169.Spec := by
  intro n
  simp only [A078514, Nat.add_sub_cancel]

end A078514

/-! ## A078514.P17873062453834797237

`eq[A051903(n+1), A074828(n+1)]+1`
-/

namespace A078514.P17873062453834797237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078514.P17873062453834797237

namespace A078514

/-- `eq[A051903(n+1), A074828(n+1)]+1` -/
def P17873062453834797237.Spec : Prop :=
  ∀ n, (P17873062453834797237.a n : ℤ) = A078514 (n + 1)

end A078514

/-! ## A078514.P17145402929445556857

`∩[A111371(n+1), A380693(n+1)]`
-/

namespace A078514.P17145402929445556857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078514.P17145402929445556857

namespace A078514

/-- `∩[A111371(n+1), A380693(n+1)]` -/
def P17145402929445556857.Spec : Prop :=
  ∀ n, (P17145402929445556857.a n : ℤ) = A078514 (n + 1)

end A078514

/-! ## A078514.P8496721920616364950

`∩[A137257(n+1), A380693(n+1)]`
-/

namespace A078514.P8496721920616364950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078514.P8496721920616364950

namespace A078514

/-- `∩[A137257(n+1), A380693(n+1)]` -/
def P8496721920616364950.Spec : Prop :=
  ∀ n, (P8496721920616364950.a n : ℤ) = A078514 (n + 1)

end A078514

/-! ## A078514.P154629475541047861

`∩[A144976(n+1), A380693(n+1)]`
-/

namespace A078514.P154629475541047861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144976 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078514.P154629475541047861

namespace A078514

/-- `∩[A144976(n+1), A380693(n+1)]` -/
def P154629475541047861.Spec : Prop :=
  ∀ n, (P154629475541047861.a n : ℤ) = A078514 (n + 1)

end A078514

/-! ## A078514.P274138599546191411

`∩[A368715(n+1), A380693(n+1)]`
-/

namespace A078514.P274138599546191411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078514.P274138599546191411

namespace A078514

/-- `∩[A368715(n+1), A380693(n+1)]` -/
def P274138599546191411.Spec : Prop :=
  ∀ n, (P274138599546191411.a n : ℤ) = A078514 (n + 1)

end A078514

/-! ## A078514.P9990099355232960749

`eq[A051903(n+1), A272565(n+1)]+1`
-/

namespace A078514.P9990099355232960749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272565 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078514.P9990099355232960749

namespace A078514

/-- `eq[A051903(n+1), A272565(n+1)]+1` -/
def P9990099355232960749.Spec : Prop :=
  ∀ n, (P9990099355232960749.a n : ℤ) = A078514 (n + 1)

end A078514

/-! ## A078514.P16623279683951662454

`A061767(eq[A020639(n+1), A051903(n+1)])`
-/

namespace A078514.P16623279683951662454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A078514.P16623279683951662454

namespace A078514

/-- `A061767(eq[A020639(n+1), A051903(n+1)])` -/
def P16623279683951662454.Spec : Prop :=
  ∀ n, P16623279683951662454.a n = A078514 (n + 1)

end A078514

/-! ## A078514.P12836810955507176879

`eq[A020639(n+1), A007814(A046523(n+1))]+1`
-/

namespace A078514.P12836810955507176879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A046523 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078514.P12836810955507176879

namespace A078514

/-- `eq[A020639(n+1), A007814(A046523(n+1))]+1` -/
def P12836810955507176879.Spec : Prop :=
  ∀ n, (P12836810955507176879.a n : ℤ) = A078514 (n + 1)

end A078514

/-!
# A078515: Numbers n such that A053597(n) sets a new record.

The programs for A078515, there is no canonical definition to state claims against.
-/

/-! ## A078515.P12199967351412625198

`A000720(A079889(n+1))`
-/

namespace A078515.P12199967351412625198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A079889 (n + 1)).toNat

end

end A078515.P12199967351412625198

/-! ## A078515.P7944504615263618098

`∑{d}[A079889(n+1), A061395(#)]`
-/

namespace A078515.P7944504615263618098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079889 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A078515.P7944504615263618098

/-! ## A078515.P3730429652747897930

`A061395(A079889(n+1)+A063524(n+4))`
-/

namespace A078515.P3730429652747897930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A079889 (n + 1) + A063524 (n + 4)).toNat

end

end A078515.P3730429652747897930

/-! ## A078515.P11902452542557117983

`A061395(A079889(n+1)*A368335(n+1))`
-/

namespace A078515.P11902452542557117983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A079889 (n + 1) * A368335 (n + 1)).toNat

end

end A078515.P11902452542557117983

/-!
# A078516: Sum of balls on the lawn for the s=4 tennis ball problem.

The programs for A078516, the canonical program `A078516.P2947223006560478910` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078516 has offset 0).

The definition of A078516 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078516.P2947223006560478910

`((4*n²+11*n+8)*A002293(n+1)-A078995(n+1))/2`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A078516

/-- `((4*n²+11*n+8)*A002293(n+1)-A078995(n+1))/2` -/
def P2947223006560478910.Spec : Prop :=
  ∀ n, P2947223006560478910.a n = (A078516 n : ℚ)

end A078516

/-!
# A078522: Numbers k such that (k+1)*(2*k+1) is a perfect square.

The programs for A078522, the canonical program `A078522.P18325188573431788692` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078522 has offset 1).

The definition of A078522 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078522.P10439574154381622169

`ogf(24x/(1-35x+35x^2-x^3))`
-/

namespace A078522.P10439574154381622169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24] [1, -35, 35, -1] n

end

end A078522.P10439574154381622169

namespace A078522

/-- `ogf(24x/(1-35x+35x^2-x^3))` -/
def P10439574154381622169.Spec : Prop :=
  ∀ n, P10439574154381622169.a n = A078522 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10439574154381622169.correct : P10439574154381622169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A078522, Nat.add_sub_cancel, A078522.P10439574154381622169.a, A078522.P18325188573431788692.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A078522

/-! ## A078522.P18325188573431788692

`34*a(n-1)-a(n-2)+24` with `a(0)=0, a(1)=24`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078522

/-- `34*a(n-1)-a(n-2)+24` -/
def P18325188573431788692.Spec : Prop :=
  ∀ n, P18325188573431788692.a n = A078522 (n + 1)

theorem P18325188573431788692.correct : P18325188573431788692.Spec := by
  intro n
  simp only [A078522, Nat.add_sub_cancel]

end A078522

/-! ## A078522.P15999683233485061827

`A008844(n)-1`
-/

namespace A078522.P15999683233485061827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008844 n - 1

end

end A078522.P15999683233485061827

namespace A078522

/-- `A008844(n)-1` -/
def P15999683233485061827.Spec : Prop :=
  ∀ n, P15999683233485061827.a n = A078522 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15999683233485061827.correct : P15999683233485061827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078522] [A078522.P15999683233485061827.a, A078522.P18325188573431788692.a] [A008844, A008844.P17120387419384741438.a]

end A078522

/-! ## A078522.P4992633523010090208

`A001653(n+1)²-1`
-/

namespace A078522.P4992633523010090208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 1) ^ 2 - 1

end

end A078522.P4992633523010090208

namespace A078522

/-- `A001653(n+1)²-1` -/
def P4992633523010090208.Spec : Prop :=
  ∀ n, P4992633523010090208.a n = A078522 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4992633523010090208.correct : P4992633523010090208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078522] [A078522.P4992633523010090208.a, A078522.P18325188573431788692.a] [A001653, A001653.P8010489916102110827.a]

end A078522

/-! ## A078522.P10713996060770039081

`A001542(n)*A001542(n+1)`
-/

namespace A078522.P10713996060770039081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 n * A001542 (n + 1)

end

end A078522.P10713996060770039081

namespace A078522

/-- `A001542(n)*A001542(n+1)` -/
def P10713996060770039081.Spec : Prop :=
  ∀ n, P10713996060770039081.a n = A078522 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10713996060770039081.correct : P10713996060770039081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078522] [A078522.P10713996060770039081.a, A078522.P18325188573431788692.a] [A001542, A001542.P12377176778292333708.a]

end A078522

/-! ## A078522.P13564884260429156768

`6*∑[34*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=4`
-/

namespace A078522.P13564884260429156768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  34 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A078522.P13564884260429156768

namespace A078522

/-- `6*∑[34*a(n-1)-a(n-2)]` -/
def P13564884260429156768.Spec : Prop :=
  ∀ n, P13564884260429156768.a n = A078522 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13564884260429156768.correct : P13564884260429156768.Spec := by
  sequence_tactic Tactics.keepers_merged [A078522] [A078522.P13564884260429156768.f1, A078522.P13564884260429156768.a, A078522.P18325188573431788692.a] []

end A078522

/-! ## A078522.P11059976827246762915

`record[1-floor(a(n-1)/(3-sqrt(8)))]-1` with `a(0)=1, a(1)=1`
-/

namespace A078522.P11059976827246762915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  1 - ⌊(f1 (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A078522.P11059976827246762915

namespace A078522

/-- `record[1-floor(a(n-1)/(3-sqrt(8)))]-1` -/
def P11059976827246762915.Spec : Prop :=
  ∀ n, P11059976827246762915.a n = A078522 (n + 1)

end A078522

/-! ## A078522.P3732523055149029883

`record[a(n-2)-2*a(n-1)]²-1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A078522.P3732523055149029883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 0] fun n f1 =>
  f1 (n - 2) - 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 - 1

end

end A078522.P3732523055149029883

namespace A078522

/-- `record[a(n-2)-2*a(n-1)]²-1` -/
def P3732523055149029883.Spec : Prop :=
  ∀ n, P3732523055149029883.a n = A078522 (n + 1)

end A078522

/-! ## A078522.P6074024995642232532

`2*A098602(n)`
-/

namespace A078522.P6074024995642232532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098602 n

end

end A078522.P6074024995642232532

namespace A078522

/-- `2*A098602(n)` -/
def P6074024995642232532.Spec : Prop :=
  ∀ n, P6074024995642232532.a n = A078522 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6074024995642232532.correct : P6074024995642232532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078522] [A078522.P6074024995642232532.a, A078522.P18325188573431788692.a] [A098602, A098602.P1906301657447036642.a, A001652, A001652.P6132989287930925608.a, A046090, A046090.P5392901098654976716.a]

end A078522

/-! ## A078522.P10210556481948356567

`A008845(n)/2`
-/

namespace A078522.P10210556481948356567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008845 n : ℚ) / 2

end

end A078522.P10210556481948356567

namespace A078522

/-- `A008845(n)/2` -/
def P10210556481948356567.Spec : Prop :=
  ∀ n, P10210556481948356567.a n = (A078522 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10210556481948356567.correct : P10210556481948356567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078522] [A078522.P10210556481948356567.a, A078522.P18325188573431788692.a] [A008845, A008845.P7229232313566230322.a]

end A078522

/-!
# A078523: Primes of the form a^2 + b^6.

The programs for A078523, there is no canonical definition to state claims against.
-/

/-! ## A078523.P11906979274195149978

`∩[A066649(n+1), A303372(n+1)]`
-/

namespace A078523.P11906979274195149978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P11906979274195149978

/-! ## A078523.P3809502964457073730

`p?[A303372(n+1)]`
-/

namespace A078523.P3809502964457073730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078523.P3809502964457073730

/-! ## A078523.P4072293197934206214

`record[p?[A303372(A052938(n))]]`
-/

namespace A078523.P4072293197934206214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (A052938 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A078523.P4072293197934206214

/-! ## A078523.P11553697533940053042

`∩[A002313(n+1), A303372(n+1)]`
-/

namespace A078523.P11553697533940053042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P11553697533940053042

/-! ## A078523.P13992938333203553344

`∩[A055025(n+1), A303372(n+1)]`
-/

namespace A078523.P13992938333203553344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P13992938333203553344

/-! ## A078523.P7126394618065356918

`∩[A073485(n+1), A303372(n+1)]`
-/

namespace A078523.P7126394618065356918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P7126394618065356918

/-! ## A078523.P8386552412099899346

`∩[A109515(n+1), A303372(n+1)]`
-/

namespace A078523.P8386552412099899346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P8386552412099899346

/-! ## A078523.P17756223451072211197

`∩[A266987(n+1), A303372(n+1)]`
-/

namespace A078523.P17756223451072211197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P17756223451072211197

/-! ## A078523.P2138419350327392931

`∩[A042998(n+1), A303372(n+1)]`
-/

namespace A078523.P2138419350327392931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P2138419350327392931

/-! ## A078523.P5434387576783843840

`∩[A045352(n+1), A303372(n+1)]`
-/

namespace A078523.P5434387576783843840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P5434387576783843840

/-! ## A078523.P2972679627467128630

`∩[A270617(n+1), A303372(n+1)]`
-/

namespace A078523.P2972679627467128630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270617 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P2972679627467128630

/-! ## A078523.P9239518962594135496

`∩[A303372(n+1), A042988(n)]`
-/

namespace A078523.P9239518962594135496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042988 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P9239518962594135496

/-! ## A078523.P1444799958541326720

`∩[A044042(n+1), A303372(n+1)]`
-/

namespace A078523.P1444799958541326720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P1444799958541326720

/-! ## A078523.P3738343326490519818

`∩[A000040(n+1), A303372(n+1)]`
-/

namespace A078523.P3738343326490519818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P3738343326490519818

/-! ## A078523.P9179518283068814167

`∩[A008578(n+1), A303372(n+1)]`
-/

namespace A078523.P9179518283068814167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P9179518283068814167

/-! ## A078523.P355886158008810591

`∩[A033946(n+1), A303372(n+1)]`
-/

namespace A078523.P355886158008810591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P355886158008810591

/-! ## A078523.P12659030763345028284

`∩[A045344(n+1), A303372(n+1)]`
-/

namespace A078523.P12659030763345028284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P12659030763345028284

/-! ## A078523.P10343125860712625933

`∩[A046022(n+1), A303372(n+1)]`
-/

namespace A078523.P10343125860712625933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P10343125860712625933

/-! ## A078523.P2028463716832673530

`∩[A051948(n+1), A303372(n+1)]`
-/

namespace A078523.P2028463716832673530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P2028463716832673530

/-! ## A078523.P17365366228002070070

`∩[A053813(n+1), A303372(n+1)]`
-/

namespace A078523.P17365366228002070070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078523.P17365366228002070070

/-!
# A078526: Probability P(n) of the occurrence of a 2D self-trapping walk of length n.

The programs for A078526, there is no canonical definition to state claims against.
-/

/-! ## A078526.P18410888845923977571

`A026741(record[A077483(n+7)])`
-/

namespace A078526.P18410888845923977571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077483 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A078526.P18410888845923977571

/-!
# A078528: Number of unconstrained walks on square lattice trapped after n steps.

The programs for A078528, there is no canonical definition to state claims against.
-/

/-! ## A078528.P13379521851123005779

`A374704(n)-A007814(A117156(n))`
-/

namespace A078528.P13379521851123005779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374704 n - A007814 (A117156 n).toNat

end

end A078528.P13379521851123005779

/-! ## A078528.P5829922546724383917

`A026819(A026709(n)*A026735(n))`
-/

namespace A078528.P5829922546724383917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (A026709 n * A026735 n).toNat

end

end A078528.P5829922546724383917

/-! ## A078528.P12914344688385642951

`A374704(n)-A341602(A001008(n+1))`
-/

namespace A078528.P12914344688385642951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374704 n - A341602 (A001008 (n + 1)).toNat

end

end A078528.P12914344688385642951

/-! ## A078528.P12795800792821417894

`A374704(n)-A337690(A374703(n+2))`
-/

namespace A078528.P12795800792821417894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374704 n - A337690 (A374703 (n + 2)).toNat

end

end A078528.P12795800792821417894

/-!
# A078529: Exponent sequence for a bilinear recursive sequence.

The programs for A078529, the canonical program `A078529.P18370992139333064592` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078529 has offset 0).

The definition of A078529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078529.P18370992139333064592

`ogf((3-5x+x^2+x^3+x^7+x^11-2x^12+3x^13)/(1-2x+x^2-x^12+2x^13-x^14))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078529

/-- `ogf((3-5x+x^2+x^3+x^7+x^11-2x^12+3x^13)/(1-2x+x^2-x^12+2x^13-x^14))` -/
def P18370992139333064592.Spec : Prop :=
  ∀ n, P18370992139333064592.a n = A078529 n

theorem P18370992139333064592.correct : P18370992139333064592.Spec := by
  intro n
  simp only [A078529]

end A078529

/-!
# A078531: Coefficients of power series that satisfies A(x)^2 - 4*x*A(x)^3 = 1, A(0)=1.

The programs for A078531, the canonical program `A078531.P10334834455419406886` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078531 has offset 0).

The definition of A078531 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A078531.P7313324218873726613

`(A085614(n+1)+A007297(n+1))/2`
-/

namespace A078531.P7313324218873726613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085614 (n + 1) + A007297 (n + 1) : ℚ) / 2

end

end A078531.P7313324218873726613

namespace A078531

/-- `(A085614(n+1)+A007297(n+1))/2` -/
def P7313324218873726613.Spec : Prop :=
  ∀ n, P7313324218873726613.a n = (A078531 n : ℚ)

end A078531

/-! ## A078531.P10334834455419406886

`A091527(n)/(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A078531

/-- `A091527(n)/(n+1)` -/
def P10334834455419406886.Spec : Prop :=
  ∀ n, P10334834455419406886.a n = (A078531 n : ℚ)

end A078531

/-! ## A078531.P2024406815256001177

`A001764(n)/A174687(n)*A091527(n)`
-/

namespace A078531.P2024406815256001177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001764 n : ℚ) / (A174687 n : ℚ) * (A091527 n : ℚ)

end

end A078531.P2024406815256001177

namespace A078531

/-- `A001764(n)/A174687(n)*A091527(n)` -/
def P2024406815256001177.Spec : Prop :=
  ∀ n, P2024406815256001177.a n = (A078531 n : ℚ)

end A078531

/-! ## A078531.P1543885464137384023

`A054335(∑[4*n])/(n+1)`
-/

namespace A078531.P1543885464137384023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054335 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A078531.P1543885464137384023

namespace A078531

/-- `A054335(∑[4*n])/(n+1)` -/
def P1543885464137384023.Spec : Prop :=
  ∀ n, P1543885464137384023.a n = (A078531 n : ℚ)

end A078531

/-! ## A078531.P3426004626814063115

`A205813(A001105(n+1))/(n+1)`
-/

namespace A078531.P3426004626814063115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205813 (A001105 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A078531.P3426004626814063115

namespace A078531

/-- `A205813(A001105(n+1))/(n+1)` -/
def P3426004626814063115.Spec : Prop :=
  ∀ n, P3426004626814063115.a n = (A078531 n : ℚ)

end A078531

/-! ## A078531.P16574244526572533248

`A330843(∑[n+3])/(n+1)`
-/

namespace A078531.P16574244526572533248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330843 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A078531.P16574244526572533248

namespace A078531

/-- `A330843(∑[n+3])/(n+1)` -/
def P16574244526572533248.Spec : Prop :=
  ∀ n, P16574244526572533248.a n = (A078531 n : ℚ)

end A078531

/-!
# A078532: Coefficients of power series that satisfies A(x)^3 - 9*x*A(x)^4 = 1, A(0)=1.

The programs for A078532, there is no canonical definition to state claims against.
-/

/-! ## A078532.P11769417274158104851

`A308358(A121401(n)²)`
-/

namespace A078532.P11769417274158104851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308358 (A121401 n ^ 2).toNat

end

end A078532.P11769417274158104851

/-!
# A078533: Coefficients of power series that satisfies A(x)^4 - 16x*A(x)^5 = 1, A(0)=1.

The programs for A078533, there is no canonical definition to state claims against.
-/

/-! ## A078533.P2466798032722664889

`A369534(n+1)+A259480(A059049(n))`
-/

namespace A078533.P2466798032722664889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369534 (n + 1) + A259480 (A059049 n).toNat

end

end A078533.P2466798032722664889

/-!
# A078534: Coefficients of power series that satisfies A(x)^5 - 25*x*A(x)^6 = 1, A(0)=1.

The programs for A078534, there is no canonical definition to state claims against.
-/

/-! ## A078534.P10111859083672865233

`A369535(n+1)+A006924(A006924(n))`
-/

namespace A078534.P10111859083672865233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369535 (n + 1) + A006924 (A006924 n).toNat

end

end A078534.P10111859083672865233

/-!
# A078536: Infinite lower triangular matrix, M, that satisfies [M^4](i,j) = M(i+1,j+1) for all i,j>=0 where [M^n](i,j) denotes the element at row i, column j, of the n-th power of matrix M, with M(0,k)=1 and M(k,k)=1 for all k>=0.

The programs for A078536, there is no canonical definition to state claims against.
-/

/-! ## A078536.P9697183965486708313

`A301342(A253145(n)+A193592(n))`
-/

namespace A078536.P9697183965486708313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301342 (A253145 n + A193592 n).toNat

end

end A078536.P9697183965486708313

/-!
# A078537: Number of partitions of 4^n into powers of 4 (without regard to order).

The programs for A078537, there is no canonical definition to state claims against.
-/

/-! ## A078537.P8169868210085364655

`∑[A111846(n)]`
-/

namespace A078537.P8169868210085364655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078537.P8169868210085364655

/-! ## A078537.P7304550973424980706

`A145515(A052905(n+2))`
-/

namespace A078537.P7304550973424980706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145515 (A052905 (n + 2)).toNat

end

end A078537.P7304550973424980706

/-! ## A078537.P14727407167963634436

`∑[A111845(∑[n])]`
-/

namespace A078537.P14727407167963634436
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111845 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078537.P14727407167963634436

/-! ## A078537.P6596117654167345946

`A005705(A294452(n))`
-/

namespace A078537.P6596117654167345946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005705 (A294452 n).toNat

end

end A078537.P6596117654167345946

/-!
# A078541: Refactorable numbers x, such that quotient x/A000005(x) equals a power of 2.

The programs for A078541, there is no canonical definition to state claims against.
-/

/-! ## A078541.P16397798505469144651

`eq[A000265(A000005(n+1)), A000265(n+1)]+1`
-/

namespace A078541.P16397798505469144651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078541.P16397798505469144651

/-! ## A078541.P947800655698559799

`∩[A143263(n+1), A162952(n+1)]`
-/

namespace A078541.P947800655698559799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143263 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078541.P947800655698559799

/-! ## A078541.P737639745777900366

`eq[A000593(A000005(n+1)), A000593(n+1)]+1`
-/

namespace A078541.P737639745777900366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078541.P737639745777900366

/-! ## A078541.P12767570747356043120

`eq[A049773(A000005(n+1)), A049773(n+1)]+1`
-/

namespace A078541.P12767570747356043120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049773 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049773 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078541.P12767570747356043120

/-! ## A078541.P9933062932645580158

`eq[A213916(A000005(n+1)), A213916(n+1)]+1`
-/

namespace A078541.P9933062932645580158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213916 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213916 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078541.P9933062932645580158

/-!
# A078542: Unbalanced composite numbers.

The programs for A078542, there is no canonical definition to state claims against.
-/

/-! ## A078542.P5969555633347044435

`∩[A002808(n+1), comp[A020492(n+1)]]`
-/

namespace A078542.P5969555633347044435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A078542.P5969555633347044435

/-! ## A078542.P15269008052178577708

`∩[A018252(n+1), comp[A020492(n+1)]]`
-/

namespace A078542.P15269008052178577708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A078542.P15269008052178577708

/-! ## A078542.P3886868722150012810

`eq[char[A020492(n+1)], A339579(n+1)]`
-/

namespace A078542.P3886868722150012810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A078542.P3886868722150012810

/-!
# A078543: Balanced refactorable numbers.

The programs for A078543, there is no canonical definition to state claims against.
-/

/-! ## A078543.P14954965642122249395

`∩[A020492(n+1), A033950(n+1)]`
-/

namespace A078543.P14954965642122249395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078543.P14954965642122249395

/-! ## A078543.P2550636969708943849

`filter[A033950(n+1), A351114(#)]`
-/

namespace A078543.P2550636969708943849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351114 (f1 j).toNat = 1) n)

end

end A078543.P2550636969708943849

/-! ## A078543.P18202730386519307674

`filter[A020492(n+1), A336040(#)]`
-/

namespace A078543.P18202730386519307674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336040 (f1 j).toNat = 1) n)

end

end A078543.P18202730386519307674

/-!
# A078544: Non-balanced numbers in A015761.

The programs for A078544, there is no canonical definition to state claims against.
-/

/-! ## A078544.P1066477553807786530

`∩[A015761(n+1), A078542(n+1)]`
-/

namespace A078544.P1066477553807786530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015761 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078542 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078544.P1066477553807786530

/-! ## A078544.P18228860918777225202

`∩[A015761(n+1)%A015768(3*(n+1)), A077801(n+1)]`
-/

namespace A078544.P18228860918777225202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015761 (n + 1)) (A015768 (3 * (n + 1)))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078544.P18228860918777225202

/-! ## A078544.P9414283385117773775

`∩[A015767(n+5)%A015768(3*(n+1)), A078550(n+1)]`
-/

namespace A078544.P9414283385117773775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015767 (n + 5)) (A015768 (3 * (n + 1)))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078544.P9414283385117773775

/-! ## A078544.P8831899960042585474

`∩[A015774(n+1)%A015768(3*(n+1)), A077801(n+1)]`
-/

namespace A078544.P8831899960042585474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015774 (n + 1)) (A015768 (3 * (n + 1)))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078544.P8831899960042585474

/-! ## A078544.P4922676530487104375

`∩[A015761(n+1)%A094470(n+2), A078550(n+1)]`
-/

namespace A078544.P4922676530487104375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015761 (n + 1)) (A094470 (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078544.P4922676530487104375

/-! ## A078544.P5790956222171941505

`∩[A015767(n+1)%A094470(n+2), A078550(n+1)]`
-/

namespace A078544.P5790956222171941505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A015767 (n + 1)) (A094470 (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078544.P5790956222171941505

/-!
# A078546: LCM of n and its nonzero decimal digits.

The programs for A078546, there is no canonical definition to state claims against.
-/

/-! ## A078546.P13234145629544305583

`lcm(n+1, A052429(n+1))`
-/

namespace A078546.P13234145629544305583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A052429 (n + 1))

end

end A078546.P13234145629544305583

/-! ## A078546.P741099008114028805

`A078547(1+n)+1+n`
-/

namespace A078546.P741099008114028805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078547 (1 + n) + (1 + n : ℤ)

end

end A078546.P741099008114028805

/-! ## A078546.P6167549644351166392

`(n+1)*floor(A078548(n+1)/(n+1))+n+1`
-/

namespace A078546.P6167549644351166392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌊(A078548 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ + (n + 1 : ℤ)

end

end A078546.P6167549644351166392

/-! ## A078546.P4554028505275510100

`A078548(n+1)+A052429(n+1)`
-/

namespace A078546.P4554028505275510100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078548 (n + 1) + A052429 (n + 1)

end

end A078546.P4554028505275510100

/-! ## A078546.P6478719782598999923

`lcm(-xor(n, -1), A062078(A004719(n+1)))`
-/

namespace A078546.P6478719782598999923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (-Int.xor (n : ℤ) (-1)) (A062078 (A004719 (n + 1)).toNat)

end

end A078546.P6478719782598999923

/-! ## A078546.P2512164152504211584

`A051173(A052429(n+1)+∑[n])`
-/

namespace A078546.P2512164152504211584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051173 (A052429 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A078546.P2512164152504211584

/-!
# A078547: a(n) = lcm(n, A052429(n)) - n.

The programs for A078547, there is no canonical definition to state claims against.
-/

/-! ## A078547.P10837041367940003409

`lcm(n+1, A052429(n+1))-(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A078547.P10837041367940003409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A052429 (n + 1)) : ℤ) - (n + 1 : ℤ)

end

end A078547.P10837041367940003409

/-! ## A078547.P6451844042796527661

`A078546(1+n)-(1+n)`
-/

namespace A078547.P6451844042796527661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078546 (1 + n) - (1 + n : ℤ)

end

end A078547.P6451844042796527661

/-! ## A078547.P3552325575381131196

`(n+1)*floor(A078548(n+1)/(n+1))`
-/

namespace A078547.P3552325575381131196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌊(A078548 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A078547.P3552325575381131196

/-! ## A078547.P14248356437346922783

`lcm(-xor(n, -1), A062078(A004719(n+1)))-(n+1)`
-/

namespace A078547.P14248356437346922783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (-Int.xor (n : ℤ) (-1)) (A062078 (A004719 (n + 1)).toNat) : ℤ) - (n + 1 : ℤ)

end

end A078547.P14248356437346922783

/-! ## A078547.P6707093876351353822

`A079781(n+1)%A078546(n+1)`
-/

namespace A078547.P6707093876351353822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079781 (n + 1)) (A078546 (n + 1))

end

end A078547.P6707093876351353822

/-! ## A078547.P3048320055548467480

`A023443(A078546(n+1)-n)`
-/

namespace A078547.P3048320055548467480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A078546 (n + 1) - (n : ℤ)).toNat

end

end A078547.P3048320055548467480

/-! ## A078547.P11678935784209726650

`A051173(A052429(n+1)+∑[n])-(n+1)`
-/

namespace A078547.P11678935784209726650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051173 (A052429 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat - (n + 1 : ℤ)

end

end A078547.P11678935784209726650

/-!
# A078548: a(n) = lcm(n, A052429(n)) - A052429(n).

The programs for A078548, there is no canonical definition to state claims against.
-/

/-! ## A078548.P6146478866057132643

`lcm(n+1, A052429(n+1))-A052429(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A078548.P6146478866057132643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A052429 (n + 1)) : ℤ) - A052429 (n + 1)

end

end A078548.P6146478866057132643

/-! ## A078548.P622323704195165908

`A078546(n+1)-A052429(n+1)`
-/

namespace A078548.P622323704195165908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078546 (n + 1) - A052429 (n + 1)

end

end A078548.P622323704195165908

/-! ## A078548.P8302771817118400280

`A078547(n+1)+1+n-A052429(n+1)`
-/

namespace A078548.P8302771817118400280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078547 (n + 1) + 1 + (n : ℤ) - A052429 (n + 1)

end

end A078548.P8302771817118400280

/-! ## A078548.P16337042282056127302

`A078546(n+1)-A062078(A004185(n+1))`
-/

namespace A078548.P16337042282056127302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078546 (n + 1) - A062078 (A004185 (n + 1)).toNat

end

end A078548.P16337042282056127302

/-! ## A078548.P14762758162103800943

`A078546(n+1)-A062078(A004719(n+1))`
-/

namespace A078548.P14762758162103800943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078546 (n + 1) - A062078 (A004719 (n + 1)).toNat

end

end A078548.P14762758162103800943

/-! ## A078548.P17791270371830896957

`A078546(n+1)-A062078(A180410(n+1))`
-/

namespace A078548.P17791270371830896957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078546 (n + 1) - A062078 (A180410 (n + 1)).toNat

end

end A078548.P17791270371830896957

/-! ## A078548.P413943015447151495

`(A000578(n)*A052429(n+1))%A078546(n+1)`
-/

namespace A078548.P413943015447151495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000578 n * A052429 (n + 1)) (A078546 (n + 1))

end

end A078548.P413943015447151495

/-! ## A078548.P11822539784700604557

`A078546(n+1)-A062078(A343750(n+1))`
-/

namespace A078548.P11822539784700604557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078546 (n + 1) - A062078 (A343750 (n + 1)).toNat

end

end A078548.P11822539784700604557

/-!
# A078550: Non-balanced numbers in A015774.

The programs for A078550, there is no canonical definition to state claims against.
-/

/-! ## A078550.P16139777411117111024

`∩[A015774(n+1), A078542(n+1)]`
-/

namespace A078550.P16139777411117111024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078542 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078550.P16139777411117111024

/-! ## A078550.P6767344389811620465

`∪[A074866(n+1), A077801(A187829(n+1))]`
-/

namespace A078550.P6767344389811620465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074866 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077801 (A187829 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A078550.P6767344389811620465

/-! ## A078550.P7191295985356380100

`∪[A074866(n+1), A077801(A077168(n))]`
-/

namespace A078550.P7191295985356380100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074866 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077801 (A077168 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A078550.P7191295985356380100

/-!
# A078551: Largest prime dividing sigma(2,n).

The programs for A078551, the canonical program `A078551.P4479326662747081933` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078551 has offset 2).

The definition of A078551 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078551.P4479326662747081933

`A006530(A001157(n+2))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A078551

/-- `A006530(A001157(n+2))` -/
def P4479326662747081933.Spec : Prop :=
  ∀ n, P4479326662747081933.a n = A078551 (n + 2)

theorem P4479326662747081933.correct : P4479326662747081933.Spec := by
  intro n
  simp only [A078551, Nat.add_sub_cancel]

end A078551

/-! ## A078551.P11445235884167306840

`A006530(∑{d}[2+n, #²])`
-/

namespace A078551.P11445235884167306840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∑ d ∈ Nat.divisors (f1 n), d ^ 2)

end

end A078551.P11445235884167306840

namespace A078551

/-- `A006530(∑{d}[2+n, #²])` -/
def P11445235884167306840.Spec : Prop :=
  ∀ n, P11445235884167306840.a n = A078551 (n + 2)

end A078551

/-! ## A078551.P2380408676905365106

`A002034(A080399(n+2))`
-/

namespace A078551.P2380408676905365106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A080399 (n + 2)).toNat

end

end A078551.P2380408676905365106

namespace A078551

/-- `A002034(A080399(n+2))` -/
def P2380408676905365106.Spec : Prop :=
  ∀ n, P2380408676905365106.a n = A078551 (n + 2)

end A078551

/-! ## A078551.P5222252401264913069

`A071190(A355038(n+2))`
-/

namespace A078551.P5222252401264913069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071190 (A355038 (n + 2)).toNat

end

end A078551.P5222252401264913069

namespace A078551

/-- `A071190(A355038(n+2))` -/
def P5222252401264913069.Spec : Prop :=
  ∀ n, P5222252401264913069.a n = A078551 (n + 2)

end A078551

/-! ## A078551.P15952511704540063809

`A025492(A328259(n+2))`
-/

namespace A078551.P15952511704540063809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (A328259 (n + 2)).toNat

end

end A078551.P15952511704540063809

namespace A078551

/-- `A025492(A328259(n+2))` -/
def P15952511704540063809.Spec : Prop :=
  ∀ n, P15952511704540063809.a n = A078551 (n + 2)

end A078551

/-!
# A078552: Largest prime dividing sigma(3,n).

The programs for A078552, the canonical program `A078552.P17214500758562532020` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078552 has offset 2).

The definition of A078552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078552.P17214500758562532020

`A006530(A001158(n+2))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A078552

/-- `A006530(A001158(n+2))` -/
def P17214500758562532020.Spec : Prop :=
  ∀ n, P17214500758562532020.a n = A078552 (n + 2)

theorem P17214500758562532020.correct : P17214500758562532020.Spec := by
  intro n
  simp only [A078552, Nat.add_sub_cancel]

end A078552

/-! ## A078552.P12690742371438987813

`p?[A034699(A007947(A091259(n+1)))]`
-/

namespace A078552.P12690742371438987813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A007947 (A091259 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078552.P12690742371438987813

namespace A078552

/-- `p?[A034699(A007947(A091259(n+1)))]` -/
def P12690742371438987813.Spec : Prop :=
  ∀ n, P12690742371438987813.a n = A078552 (n + 2)

end A078552

/-! ## A078552.P15452065663743862480

`A006530(∏{p}[∑{d}[n+2, #^3], #])`
-/

namespace A078552.P15452065663743862480
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A078552.P15452065663743862480

namespace A078552

/-- `A006530(∏{p}[∑{d}[n+2, #^3], #])` -/
def P15452065663743862480.Spec : Prop :=
  ∀ n, P15452065663743862480.a n = A078552 (n + 2)

end A078552

/-! ## A078552.P14989088334707982929

`A300518(A080238(n+2))`
-/

namespace A078552.P14989088334707982929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300518 (A080238 (n + 2)).toNat

end

end A078552.P14989088334707982929

namespace A078552

/-- `A300518(A080238(n+2))` -/
def P14989088334707982929.Spec : Prop :=
  ∀ n, P14989088334707982929.a n = A078552 (n + 2)

end A078552

/-! ## A078552.P14874334879195904922

`A345931(A091259(n+2))`
-/

namespace A078552.P14874334879195904922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345931 (A091259 (n + 2)).toNat

end

end A078552.P14874334879195904922

namespace A078552

/-- `A345931(A091259(n+2))` -/
def P14874334879195904922.Spec : Prop :=
  ∀ n, P14874334879195904922.a n = A078552 (n + 2)

end A078552

/-!
# A078553: Largest prime dividing sigma(4,n).

The programs for A078553, the canonical program `A078553.P15455178871410636653` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078553 has offset 2).

The definition of A078553 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001159, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078553.P15455178871410636653

`A006530(A001159(n+2))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A078553

/-- `A006530(A001159(n+2))` -/
def P15455178871410636653.Spec : Prop :=
  ∀ n, P15455178871410636653.a n = A078553 (n + 2)

theorem P15455178871410636653.correct : P15455178871410636653.Spec := by
  intro n
  simp only [A078553, Nat.add_sub_cancel]

end A078553

/-! ## A078553.P6256859892728288355

`A078551(A355038(n+2))`
-/

namespace A078553.P6256859892728288355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078551 (A355038 (n + 2)).toNat

end

end A078553.P6256859892728288355

namespace A078553

/-- `A078551(A355038(n+2))` -/
def P6256859892728288355.Spec : Prop :=
  ∀ n, P6256859892728288355.a n = A078553 (n + 2)

end A078553

/-! ## A078553.P15284840333033109979

`A006530(∑{d}[n+2, #^4])`
-/

namespace A078553.P15284840333033109979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∑ d ∈ Nat.divisors (f1 n), d ^ 4)

end

end A078553.P15284840333033109979

namespace A078553

/-- `A006530(∑{d}[n+2, #^4])` -/
def P15284840333033109979.Spec : Prop :=
  ∀ n, P15284840333033109979.a n = A078553 (n + 2)

end A078553

/-! ## A078553.P675661081327568767

`A300518(A017671(n+2))`
-/

namespace A078553.P675661081327568767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300518 (A017671 (n + 2)).toNat

end

end A078553.P675661081327568767

namespace A078553

/-- `A300518(A017671(n+2))` -/
def P675661081327568767.Spec : Prop :=
  ∀ n, P675661081327568767.a n = A078553 (n + 2)

end A078553

/-! ## A078553.P8435719090427362495

`A002034(A017671(n+2))`
-/

namespace A078553.P8435719090427362495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A017671 (n + 2)).toNat

end

end A078553.P8435719090427362495

namespace A078553

/-- `A002034(A017671(n+2))` -/
def P8435719090427362495.Spec : Prop :=
  ∀ n, P8435719090427362495.a n = A078553 (n + 2)

end A078553

/-!
# A078554: Largest prime dividing sigma(5,n).

The programs for A078554, the canonical program `A078554.P10578055555926618645` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078554 has offset 2).

The definition of A078554 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001160, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078554.P10578055555926618645

`A006530(A001160(n+2))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A078554

/-- `A006530(A001160(n+2))` -/
def P10578055555926618645.Spec : Prop :=
  ∀ n, P10578055555926618645.a n = A078554 (n + 2)

theorem P10578055555926618645.correct : P10578055555926618645.Spec := by
  intro n
  simp only [A078554, Nat.add_sub_cancel]

end A078554

/-!
# A078555: Number of balanced numbers > 2^(n-1) and <= 2^n.

The programs for A078555, there is no canonical definition to state claims against.
-/

/-! ## A078555.P6754916551095284630

`runs[ceil(log2(A020492(n+1)))]`
-/

namespace A078555.P6754916551095284630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A020492 (n + 1) : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A078555.P6754916551095284630

/-!
# A078556: Moebius mu of balanced numbers.

The programs for A078556, there is no canonical definition to state claims against.
-/

/-! ## A078556.P3602625679871130942

`A008683(A020492(n+1))`
-/

namespace A078556.P3602625679871130942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A020492 (n + 1)).toNat

end

end A078556.P3602625679871130942

/-! ## A078556.P7638769597885062227

`∏{e}[A020492(1+n), A016411(#)]`
-/

namespace A078556.P7638769597885062227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A016411 (Nat.factorization (f1 n).natAbs p)

end

end A078556.P7638769597885062227

/-! ## A078556.P14737704894856998595

`∏{e}[A020492(1+n), A240328(#)]`
-/

namespace A078556.P14737704894856998595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A240328 (Nat.factorization (f1 n).natAbs p)

end

end A078556.P14737704894856998595

/-! ## A078556.P12612658971889975319

`∏{e}[A020492(n+1), A057094(A000124(#))]`
-/

namespace A078556.P12612658971889975319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A057094 (A000124 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A078556.P12612658971889975319

/-! ## A078556.P14501828748711611856

`∏{e}[A020492(n+1), A015920(A076304(#))]`
-/

namespace A078556.P14501828748711611856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A015920 (A076304 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A078556.P14501828748711611856

/-! ## A078556.P13211132265812467252

`∏{e}[A020492(n+1), A302234(A001222(#)+1)]`
-/

namespace A078556.P13211132265812467252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A302234 (A001222 (Nat.factorization (f1 n).natAbs p) + 1).toNat

end

end A078556.P13211132265812467252

/-!
# A078557: Squarefree balanced numbers (i.e., squarefree members of A020492).

The programs for A078557, there is no canonical definition to state claims against.
-/

/-! ## A078557.P6934010146688805624

`∩[A258077(n+1), A335288(n+1)]`
-/

namespace A078557.P6934010146688805624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258077 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335288 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P6934010146688805624

/-! ## A078557.P15589523446631080949

`∩[A123041(n+1), A258077(n+1)]`
-/

namespace A078557.P15589523446631080949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P15589523446631080949

/-! ## A078557.P9072613120522813977

`∩[A020492(1+n), A123041(n+1)]`
-/

namespace A078557.P9072613120522813977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P9072613120522813977

/-! ## A078557.P4026815967063130860

`A020492(eq[1, A078556(n+1)²]+1)`
-/

namespace A078557.P4026815967063130860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078556 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A078557.P4026815967063130860

/-! ## A078557.P9979412706141008304

`record[lcm(A020492(n+1), A078556(n+1))]`
-/

namespace A078557.P9979412706141008304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020492 (n + 1)) (A078556 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A078557.P9979412706141008304

/-! ## A078557.P11513926113176347034

`∩[A122839(n+1), A258077(n+1)]`
-/

namespace A078557.P11513926113176347034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122839 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P11513926113176347034

/-! ## A078557.P4542294796237262407

`∩[A015771(n+1), A123041(n+1)]`
-/

namespace A078557.P4542294796237262407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P4542294796237262407

/-! ## A078557.P10429944229283414003

`∩[A015765(n+1), A123041(n+1)]`
-/

namespace A078557.P10429944229283414003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P10429944229283414003

/-! ## A078557.P13319744678603006294

`∩[A015769(n+1), A123041(n+1)]`
-/

namespace A078557.P13319744678603006294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P13319744678603006294

/-! ## A078557.P11242881258725101175

`∩[A020492(n+1), A353869(n+1)]`
-/

namespace A078557.P11242881258725101175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P11242881258725101175

/-! ## A078557.P9396384049435578204

`∩[A121556(n+1), A353869(n+1)]`
-/

namespace A078557.P9396384049435578204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P9396384049435578204

/-! ## A078557.P423867162539486289

`∩[A122839(n+1), A353869(n+1)]`
-/

namespace A078557.P423867162539486289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122839 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P423867162539486289

/-! ## A078557.P13577267286464910730

`∩[A123041(n+1), A353869(n+1)]`
-/

namespace A078557.P13577267286464910730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P13577267286464910730

/-! ## A078557.P10378025207285180081

`∩[A258077(n+1), A353869(n+1)]`
-/

namespace A078557.P10378025207285180081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258077 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P10378025207285180081

/-! ## A078557.P11871827975727235927

`∩[A335288(n+1), A353869(n+1)]`
-/

namespace A078557.P11871827975727235927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P11871827975727235927

/-! ## A078557.P1547830576067612465

`∩[A015763(n+1), A123041(n+1)]`
-/

namespace A078557.P1547830576067612465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078557.P1547830576067612465

/-! ## A078557.P7626647010243316725

`record[∏{p}[A020492(n+1), #]]`
-/

namespace A078557.P7626647010243316725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A078557.P7626647010243316725

/-!
# A078558: GCD of sigma(p#) and phi(p#) where p# = A002110(n) is the product of the first n primes.

The programs for A078558, the canonical program `A078558.P8931998303314457670` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078558 has offset 1).

The definition of A078558 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078558.P8931998303314457670

`gcd(A005867(n+1), A054640(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A078558

/-- `gcd(A005867(n+1), A054640(n+1))` -/
def P8931998303314457670.Spec : Prop :=
  ∀ n, (P8931998303314457670.a n : ℤ) = A078558 (n + 1)

theorem P8931998303314457670.correct : P8931998303314457670.Spec := by
  intro n
  simp only [A078558, Nat.add_sub_cancel]

end A078558

/-! ## A078558.P11485134110070864950

`A005867(n+1)/A078560(n+1)`
-/

namespace A078558.P11485134110070864950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005867 (n + 1) : ℚ) / (A078560 (n + 1) : ℚ)

end

end A078558.P11485134110070864950

namespace A078558

/-- `A005867(n+1)/A078560(n+1)` -/
def P11485134110070864950.Spec : Prop :=
  ∀ n, P11485134110070864950.a n = (A078558 (n + 1) : ℚ)

end A078558

/-! ## A078558.P17644702005465496913

`A054640(n+1)/A078559(n+1)`
-/

namespace A078558.P17644702005465496913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054640 (n + 1) : ℚ) / (A078559 (n + 1) : ℚ)

end

end A078558.P17644702005465496913

namespace A078558

/-- `A054640(n+1)/A078559(n+1)` -/
def P17644702005465496913.Spec : Prop :=
  ∀ n, P17644702005465496913.a n = (A078558 (n + 1) : ℚ)

end A078558

/-! ## A078558.P11930131683612491728

`∏[A008864(n+1)]/A078559(n+1)`
-/

namespace A078558.P11930131683612491728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A078559 (n + 1) : ℚ)

end

end A078558.P11930131683612491728

namespace A078558

/-- `∏[A008864(n+1)]/A078559(n+1)` -/
def P11930131683612491728.Spec : Prop :=
  ∀ n, P11930131683612491728.a n = (A078558 (n + 1) : ℚ)

end A078558

/-! ## A078558.P3243201579170127997

`(A002110(n+1)-A053144(n+1))/A078560(n+1)`
-/

namespace A078558.P3243201579170127997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n + 1) - A053144 (n + 1) : ℚ) / (A078560 (n + 1) : ℚ)

end

end A078558.P3243201579170127997

namespace A078558

/-- `(A002110(n+1)-A053144(n+1))/A078560(n+1)` -/
def P3243201579170127997.Spec : Prop :=
  ∀ n, P3243201579170127997.a n = (A078558 (n + 1) : ℚ)

end A078558

/-!
# A078559: Numerator of Product_{i=1..n} (p_i + 1)/(p_i - 1) where p_i is the i-th prime.

The programs for A078559, the canonical program `A078559.P2068889440382539435` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078559 has offset 1).

The definition of A078559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078559.P2068889440382539435

`A054640(n+1)/A078558(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A078559

/-- `A054640(n+1)/A078558(n+1)` -/
def P2068889440382539435.Spec : Prop :=
  ∀ n, P2068889440382539435.a n = (A078559 (n + 1) : ℚ)

end A078559

/-! ## A078559.P5499570670502255182

`∏[A008864(n+1)]/A078558(n+1)`
-/

namespace A078559.P5499570670502255182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A078558 (n + 1) : ℚ)

end

end A078559.P5499570670502255182

namespace A078559

/-- `∏[A008864(n+1)]/A078558(n+1)` -/
def P5499570670502255182.Spec : Prop :=
  ∀ n, P5499570670502255182.a n = (A078559 (n + 1) : ℚ)

end A078559

/-! ## A078559.P4624770510749441235

`A054640(n+1)/A005867(n+1)*A078560(n+1)`
-/

namespace A078559.P4624770510749441235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054640 (n + 1) : ℚ) / (A005867 (n + 1) : ℚ) * (A078560 (n + 1) : ℚ)

end

end A078559.P4624770510749441235

namespace A078559

/-- `A054640(n+1)/A005867(n+1)*A078560(n+1)` -/
def P4624770510749441235.Spec : Prop :=
  ∀ n, P4624770510749441235.a n = (A078559 (n + 1) : ℚ)

end A078559

/-!
# A078560: Denominator of Product_{i=1..n} (p_i+1)/(p_i-1). Numerators are in A078559.

The programs for A078560, there is no canonical definition to state claims against.
-/

/-! ## A078560.P15226489491292181899

`A005867(n+1)/A078558(n+1)`
-/

namespace A078560.P15226489491292181899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005867 (n + 1) : ℚ) / (A078558 (n + 1) : ℚ)

end

end A078560.P15226489491292181899

/-! ## A078560.P17785477736360013204

`A005867(n+1)/A054640(n+1)*A078559(n+1)`
-/

namespace A078560.P17785477736360013204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005867 (n + 1) : ℚ) / (A054640 (n + 1) : ℚ) * (A078559 (n + 1) : ℚ)

end

end A078560.P17785477736360013204

/-!
# A078561: p, p+4 and p+10 are consecutive primes.

The programs for A078561, there is no canonical definition to state claims against.
-/

/-! ## A078561.P16271827466390619732

`∩[A046136(n+1), A286313(n+1)]`
-/

namespace A078561.P16271827466390619732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P16271827466390619732

/-! ## A078561.P14043647846164204512

`∩[A029710(n+1), A286313(n+1)]`
-/

namespace A078561.P14043647846164204512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P14043647846164204512

/-! ## A078561.P2358633466748653875

`∩[A015913(n+1), A286313(n+1)]`
-/

namespace A078561.P2358633466748653875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P2358633466748653875

/-! ## A078561.P7500654654624970627

`∩[A172238(n+1), A286313(n+1)]`
-/

namespace A078561.P7500654654624970627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P7500654654624970627

/-! ## A078561.P16146381288705260332

`∩[A164572(n+1), A286313(n+1)]`
-/

namespace A078561.P16146381288705260332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P16146381288705260332

/-! ## A078561.P8308639288367243926

`∩[A056772(n+1), A286313(n+1)]`
-/

namespace A078561.P8308639288367243926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P8308639288367243926

/-! ## A078561.P12286177994912364975

`p?[A031924(n+1)-4]`
-/

namespace A078561.P12286177994912364975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078561.P12286177994912364975

/-! ## A078561.P8972822426307480427

`∩[A111980(n+1), A286313(n+1)]`
-/

namespace A078561.P8972822426307480427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P8972822426307480427

/-! ## A078561.P18375686690847963430

`∩[A286313(n+1), A394735(n+1)]`
-/

namespace A078561.P18375686690847963430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P18375686690847963430

/-! ## A078561.P5714961748346978127

`p?[A072571(n+1)-7]`
-/

namespace A078561.P5714961748346978127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072571 (n + 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078561.P5714961748346978127

/-! ## A078561.P12155671099144738857

`∩[A061771(n+1), A286313(n+1)]`
-/

namespace A078561.P12155671099144738857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P12155671099144738857

/-! ## A078561.P9721915477367663191

`∩[A098059(n+1), A286313(n+1)]`
-/

namespace A078561.P9721915477367663191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098059 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P9721915477367663191

/-! ## A078561.P8019642588319838560

`∩[A046136(n+1), A063535(n+1)]`
-/

namespace A078561.P8019642588319838560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P8019642588319838560

/-! ## A078561.P5918481722431676100

`∩[A063535(n+1), A086135(n+1)]`
-/

namespace A078561.P5918481722431676100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P5918481722431676100

/-! ## A078561.P2851929325081569910

`∩[A063535(n+1), A286313(n+1)]`
-/

namespace A078561.P2851929325081569910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P2851929325081569910

/-! ## A078561.P12983400563204703977

`∩[A147813(n+1), A286313(n+1)]`
-/

namespace A078561.P12983400563204703977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P12983400563204703977

/-! ## A078561.P8717085734253130535

`∩[A253969(n+1), A286313(n+1)]`
-/

namespace A078561.P8717085734253130535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P8717085734253130535

/-! ## A078561.P10650454733705266404

`∩[A140555(n+1), A286313(n+1)]`
-/

namespace A078561.P10650454733705266404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140555 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P10650454733705266404

/-! ## A078561.P6180813304017332462

`p?[A000040(A320701(n+1))-4]`
-/

namespace A078561.P6180813304017332462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320701 (n + 1)).toNat - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078561.P6180813304017332462

/-! ## A078561.P662872645309055083

`∩[A172367(n+1), A286313(n+1)]`
-/

namespace A078561.P662872645309055083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078561.P662872645309055083

/-!
# A078562: p, p+6 and p+10 are consecutive primes.

The programs for A078562, there is no canonical definition to state claims against.
-/

/-! ## A078562.P4998818403634397119

`∩[A046139(n+1), A286313(n+1)]`
-/

namespace A078562.P4998818403634397119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P4998818403634397119

/-! ## A078562.P14020150915778495910

`∩[A046139(n+1), A052158(n+1)]`
-/

namespace A078562.P14020150915778495910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P14020150915778495910

/-! ## A078562.P18349556597711045067

`∩[A052158(n+1), A086135(n+1)]`
-/

namespace A078562.P18349556597711045067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P18349556597711045067

/-! ## A078562.P17071053351415886614

`∩[A052158(n+1), A286313(n+1)]`
-/

namespace A078562.P17071053351415886614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P17071053351415886614

/-! ## A078562.P12011762748274693652

`∩[A015916(n+1), A052158(n+1)]`
-/

namespace A078562.P12011762748274693652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P12011762748274693652

/-! ## A078562.P13753381044429104684

`∩[A023203(n+1), A052158(n+1)]`
-/

namespace A078562.P13753381044429104684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P13753381044429104684

/-! ## A078562.P16696622588121656670

`∩[A052158(n+1), A262086(n+1)]`
-/

namespace A078562.P16696622588121656670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P16696622588121656670

/-! ## A078562.P1203973354589968308

`p?[A031924(n+1)+10]-10`
-/

namespace A078562.P1203973354589968308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 10

end

end A078562.P1203973354589968308

/-! ## A078562.P7234797368487078694

`∩[A015916(n+1), A031924(n+1)]`
-/

namespace A078562.P7234797368487078694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P7234797368487078694

/-! ## A078562.P8600065777590665337

`∩[A023203(n+1), A031924(n+1)]`
-/

namespace A078562.P8600065777590665337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P8600065777590665337

/-! ## A078562.P16224409390772876842

`∩[A031924(n+1), A046139(n+1)]`
-/

namespace A078562.P16224409390772876842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P16224409390772876842

/-! ## A078562.P14783201140233106221

`∩[A031924(n+1), A086135(n+1)]`
-/

namespace A078562.P14783201140233106221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P14783201140233106221

/-! ## A078562.P8038823954140471083

`∩[A031924(n+1), A262086(n+1)]`
-/

namespace A078562.P8038823954140471083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P8038823954140471083

/-! ## A078562.P10130282859905579296

`∩[A031924(n+1), A286313(n+1)]`
-/

namespace A078562.P10130282859905579296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P10130282859905579296

/-! ## A078562.P8110372109803074570

`∩[A015914(n+1), A286313(n+1)]`
-/

namespace A078562.P8110372109803074570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P8110372109803074570

/-! ## A078562.P3008486071958269544

`∩[A023201(n+1), A286313(n+1)]`
-/

namespace A078562.P3008486071958269544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P3008486071958269544

/-! ## A078562.P11589039480860927331

`∩[A262084(n+1), A286313(n+1)]`
-/

namespace A078562.P11589039480860927331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P11589039480860927331

/-! ## A078562.P14688306588340185200

`∩[A015916(n+1), A258578(n+1)]`
-/

namespace A078562.P14688306588340185200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P14688306588340185200

/-! ## A078562.P4680015125900956485

`∩[A023203(n+1), A258578(n+1)]`
-/

namespace A078562.P4680015125900956485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P4680015125900956485

/-! ## A078562.P9120283109266201907

`∩[A046139(n+1), A258578(n+1)]`
-/

namespace A078562.P9120283109266201907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078562.P9120283109266201907

/-!
# A078563: a(n) is the least positive integer k such that g(k) = n*g(k-1), where g(k) = prime(k+1) - prime(k).

The programs for A078563, there is no canonical definition to state claims against.
-/

/-! ## A078563.P6490080914250396046

`A000720(A179210(n+1))`
-/

namespace A078563.P6490080914250396046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A179210 (n + 1)).toNat

end

end A078563.P6490080914250396046

/-! ## A078563.P17622346937590741442

`A304106(A181994(n+1))`
-/

namespace A078563.P17622346937590741442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304106 (A181994 (n + 1)).toNat

end

end A078563.P17622346937590741442

/-! ## A078563.P17829562986940919814

`A061395(2*A179210(n+1))`
-/

namespace A078563.P17829562986940919814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A179210 (n + 1)).toNat

end

end A078563.P17829562986940919814

/-! ## A078563.P7526232985145463892

`A354871(A179210(n+1)%A055409(n+4))`
-/

namespace A078563.P7526232985145463892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354871 (Int.tmod (A179210 (n + 1)) (A055409 (n + 4))).toNat

end

end A078563.P7526232985145463892

/-!
# A078564: Number of (simple, undirected, unlabeled, connected) graphs with n vertices which contain no induced subgraph isomorphic to the complement of P5 (the "house" graph).

The programs for A078564, there is no canonical definition to state claims against.
-/

/-! ## A078564.P4516001730090027604

`A050499(n*n!+2)-a(C(2, n))` with `a(0)=1, a(1)=1`
-/

namespace A078564.P4516001730090027604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A050499 (n * Nat.factorial n + 2) - a (Nat.choose 2 n)

end

end A078564.P4516001730090027604

/-! ## A078564.P964579802899242418

`A110655(2*A013170(n))`
-/

namespace A078564.P964579802899242418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (2 * A013170 n).toNat

end

end A078564.P964579802899242418

/-! ## A078564.P4558129697995916064

`A245573(5*A013170(n))`
-/

namespace A078564.P4558129697995916064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245573 (5 * A013170 n).toNat

end

end A078564.P4558129697995916064

/-!
# A078565: Number of zeros in the binary expansion of n!.

The programs for A078565, there is no canonical definition to state claims against.
-/

/-! ## A078565.P5400389253826668613

`A072831(n)-A079584(n)`
-/

namespace A078565.P5400389253826668613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072831 n - A079584 n

end

end A078565.P5400389253826668613

/-! ## A078565.P5538478963408526230

`A067850(n)+1-A079584(n)`
-/

namespace A078565.P5538478963408526230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067850 n + (1 - A079584 n)

end

end A078565.P5538478963408526230

/-! ## A078565.P14614418144824899741

`A072831(n)-(n!-A245087(n))`
-/

namespace A078565.P14614418144824899741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072831 n - ((Nat.factorial n : ℤ) - A245087 n)

end

end A078565.P14614418144824899741

/-! ## A078565.P14651964123673980909

`A072831(n)+A245087(n)-A000142(n)`
-/

namespace A078565.P14651964123673980909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072831 n + (A245087 n - A000142 n)

end

end A078565.P14651964123673980909

/-! ## A078565.P13094450191462391855

`(A245087(n)+A072831(n))%A004154(n)`
-/

namespace A078565.P13094450191462391855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A245087 n + A072831 n) (A004154 n)

end

end A078565.P13094450191462391855

/-!
# A078566: Number of (simple, undirected, unlabeled, connected) graphs with n vertices which contain no induced subgraph isomorphic to a C5 (the cycle on 5 vertices).

The programs for A078566, there is no canonical definition to state claims against.
-/

/-! ## A078566.P359618973752720482

`n*A245454(a(n-1))` with `a(0)=1`
-/

namespace A078566.P359618973752720482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A245454 (a (n - 1)).toNat

end

end A078566.P359618973752720482

/-! ## A078566.P10576726974458181211

`A028310(n*A026834(n!))`
-/

namespace A078566.P10576726974458181211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ((n : ℤ) * A026834 (Nat.factorial n)).toNat

end

end A078566.P10576726974458181211

/-! ## A078566.P17164036177500030706

`lcm(A026834(n!), A028310(n))`
-/

namespace A078566.P17164036177500030706
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A026834 (Nat.factorial n)) (A028310 n)

end

end A078566.P17164036177500030706

/-!
# A078567: Number of arithmetic subsequences of [1..n] with length > 1.

The programs for A078567, the canonical program `A078567.P5731841031974544889` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078567 has offset 1).

The definition of A078567 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078567.P5731841031974544889

`∑{#}[n, (n+1-(#+1))*A000005(#+1)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A078567

/-- `∑{#}[n, (n+1-(#+1))*A000005(#+1)]` -/
def P5731841031974544889.Spec : Prop :=
  ∀ n, P5731841031974544889.a n = A078567 (n + 1)

theorem P5731841031974544889.correct : P5731841031974544889.Spec := by
  intro n
  simp only [A078567, Nat.add_sub_cancel]

end A078567

/-! ## A078567.P6368184099968087044

`∑[∑[∑{d}[n, ceil(acot(#))]]]`
-/

namespace A078567.P6368184099968087044
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), ⌈SequenceMachineLib.acot (d : ℝ)⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P6368184099968087044

namespace A078567

/-- `∑[∑[∑{d}[n, ceil(acot(#))]]]` -/
def P6368184099968087044.Spec : Prop :=
  ∀ n, P6368184099968087044.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P1546433028043554864

`∑[∑[∑{d}[n, ceil(1/#)]]]`
-/

namespace A078567.P1546433028043554864
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), ⌈1 / (d : ℚ)⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P1546433028043554864

namespace A078567

/-- `∑[∑[∑{d}[n, ceil(1/#)]]]` -/
def P1546433028043554864.Spec : Prop :=
  ∀ n, P1546433028043554864.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P12771614684936542165

`∑[∑[∏{e}[n, 1+#]]-1]`
-/

namespace A078567.P12771614684936542165
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (1 + Nat.factorization (f3 n) p)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P12771614684936542165

namespace A078567

/-- `∑[∑[∏{e}[n, 1+#]]-1]` -/
def P12771614684936542165.Spec : Prop :=
  ∀ n, P12771614684936542165.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P590003033967278087

`∑[∑[∏{e}[n, #+1]%(1+n)]]`
-/

namespace A078567.P590003033967278087
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)) % (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P590003033967278087

namespace A078567

/-- `∑[∑[∏{e}[n, #+1]%(1+n)]]` -/
def P590003033967278087.Spec : Prop :=
  ∀ n, (P590003033967278087.a n : ℤ) = A078567 (n + 1)

end A078567

/-! ## A078567.P7771766913463113887

`∑[∑[∑{d}[n, (n+1)%#]]]+∑[n]`
-/

namespace A078567.P7771766913463113887
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), (n + 1) % d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f4 j

end

end A078567.P7771766913463113887

namespace A078567

/-- `∑[∑[∑{d}[n, (n+1)%#]]]+∑[n]` -/
def P7771766913463113887.Spec : Prop :=
  ∀ n, (P7771766913463113887.a n : ℤ) = A078567 (n + 1)

end A078567

/-! ## A078567.P3133068133727404688

`∑[A006218(n)]`
-/

namespace A078567.P3133068133727404688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P3133068133727404688

namespace A078567

/-- `∑[A006218(n)]` -/
def P3133068133727404688.Spec : Prop :=
  ∀ n, P3133068133727404688.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P4197922321703104668

`∑[A054519(n)-1]`
-/

namespace A078567.P4197922321703104668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P4197922321703104668

namespace A078567

/-- `∑[A054519(n)-1]` -/
def P4197922321703104668.Spec : Prop :=
  ∀ n, P4197922321703104668.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P17141777296792753686

`∑[A325459(n)]+n²`
-/

namespace A078567.P17141777296792753686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325459 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A078567.P17141777296792753686

namespace A078567

/-- `∑[A325459(n)]+n²` -/
def P17141777296792753686.Spec : Prop :=
  ∀ n, P17141777296792753686.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P4098505635818609122

`∑[∑[A032741(n)]+n]`
-/

namespace A078567.P4098505635818609122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P4098505635818609122

namespace A078567

/-- `∑[∑[A032741(n)]+n]` -/
def P4098505635818609122.Spec : Prop :=
  ∀ n, P4098505635818609122.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P3446262892336983750

`∑[A350102(n+1)-2]`
-/

namespace A078567.P3446262892336983750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350102 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P3446262892336983750

namespace A078567

/-- `∑[A350102(n+1)-2]` -/
def P3446262892336983750.Spec : Prop :=
  ∀ n, P3446262892336983750.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P3396521771637428324

`A330285(n+1)+∑[n]`
-/

namespace A078567.P3396521771637428324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330285 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A078567.P3396521771637428324

namespace A078567

/-- `A330285(n+1)+∑[n]` -/
def P3396521771637428324.Spec : Prop :=
  ∀ n, P3396521771637428324.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P5019482700416576308

`A051336(n+1)-(n+1)`
-/

namespace A078567.P5019482700416576308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051336 (n + 1) - (n + 1 : ℤ)

end

end A078567.P5019482700416576308

namespace A078567

/-- `A051336(n+1)-(n+1)` -/
def P5019482700416576308.Spec : Prop :=
  ∀ n, P5019482700416576308.a n = A078567 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5019482700416576308.correct : P5019482700416576308.Spec := by
  intro n
  simp only [A078567, Nat.add_sub_cancel, A078567.P5019482700416576308.a, A078567.P5731841031974544889.f1, A078567.P5731841031974544889.a, A000005, A000005.P16091521709108585461.a, A051336, A051336.P10619382866540462649.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A078567

/-! ## A078567.P17311410459269463146

`∑[A106633(n)]-(n+1)²`
-/

namespace A078567.P17311410459269463146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A078567.P17311410459269463146

namespace A078567

/-- `∑[A106633(n)]-(n+1)²` -/
def P17311410459269463146.Spec : Prop :=
  ∀ n, P17311410459269463146.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P9466850968058748874

`∑[A006590(n+1)-(n+1)]`
-/

namespace A078567.P9466850968058748874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006590 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P9466850968058748874

namespace A078567

/-- `∑[A006590(n+1)-(n+1)]` -/
def P9466850968058748874.Spec : Prop :=
  ∀ n, P9466850968058748874.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P2998182421693746535

`∑[A000005(n)+a(n-1)]` with `a(0)=0`
-/

namespace A078567.P2998182421693746535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A000005 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P2998182421693746535

namespace A078567

/-- `∑[A000005(n)+a(n-1)]` -/
def P2998182421693746535.Spec : Prop :=
  ∀ n, P2998182421693746535.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P9063401298436895667

`a(n-1)+A002541(n)+n` with `a(0)=0`
-/

namespace A078567.P9063401298436895667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (A002541 n + (n : ℤ))

end

end A078567.P9063401298436895667

namespace A078567

/-- `a(n-1)+A002541(n)+n` -/
def P9063401298436895667.Spec : Prop :=
  ∀ n, P9063401298436895667.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P7938832342240164749

`∑[∑[A000005(abs(1-n)+1)]-2]`
-/

namespace A078567.P7938832342240164749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (|1 - (n : ℤ)| + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P7938832342240164749

namespace A078567

/-- `∑[∑[A000005(abs(1-n)+1)]-2]` -/
def P7938832342240164749.Spec : Prop :=
  ∀ n, P7938832342240164749.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P8335744833151802922

`A281376(n+1)+A006578(n)`
-/

namespace A078567.P8335744833151802922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281376 (n + 1) + A006578 n

end

end A078567.P8335744833151802922

namespace A078567

/-- `A281376(n+1)+A006578(n)` -/
def P8335744833151802922.Spec : Prop :=
  ∀ n, P8335744833151802922.a n = A078567 (n + 1)

end A078567

/-! ## A078567.P6908405114835494505

`∑[∑[A320111(A257088(n))]-1]`
-/

namespace A078567.P6908405114835494505
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (A257088 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078567.P6908405114835494505

namespace A078567

/-- `∑[∑[A320111(A257088(n))]-1]` -/
def P6908405114835494505.Spec : Prop :=
  ∀ n, P6908405114835494505.a n = A078567 (n + 1)

end A078567

/-!
# A078568: Repunits concatenated with A000422, where A000422 is the concatenation of numbers from n down to 1.

The programs for A078568, there is no canonical definition to state claims against.
-/

/-! ## A078568.P16939825376066930817

`A052246(A029965(n+1))+A002275(2*(n+1))`
-/

namespace A078568.P16939825376066930817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052246 (A029965 (n + 1)).toNat + A002275 (2 * (n + 1))

end

end A078568.P16939825376066930817

/-!
# A078569: Numbers k such that A078568(k) is prime.

The programs for A078569, there is no canonical definition to state claims against.
-/

/-! ## A078569.P12999781253841367176

`or(A001108(n), A088177(A001019(n)))`
-/

namespace A078569.P12999781253841367176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001108 n) (A088177 (A001019 n).toNat)

end

end A078569.P12999781253841367176

/-!
# A078570: Number of distinct prime factors of the average of n-th twin prime pair.

The programs for A078570, the canonical program `A078570.P17012133397264023821` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078570 has offset 1).

The definition of A078570 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078570.P17012133397264023821

`A001221(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078570

/-- `A001221(A014574(n+1))` -/
def P17012133397264023821.Spec : Prop :=
  ∀ n, P17012133397264023821.a n = A078570 (n + 1)

theorem P17012133397264023821.correct : P17012133397264023821.Spec := by
  intro n
  simp only [A078570, Nat.add_sub_cancel]

end A078570

/-! ## A078570.P15247907027037297185

`∑{e}[A078579(1+n), #]`
-/

namespace A078570.P15247907027037297185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078579 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A078570.P15247907027037297185

namespace A078570

/-- `∑{e}[A078579(1+n), #]` -/
def P15247907027037297185.Spec : Prop :=
  ∀ n, (P15247907027037297185.a n : ℤ) = A078570 (n + 1)

end A078570

/-! ## A078570.P15466841221198764397

`∑{e}[∏{p}[A014574(n+1), #], #]`
-/

namespace A078570.P15466841221198764397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A078570.P15466841221198764397

namespace A078570

/-- `∑{e}[∏{p}[A014574(n+1), #], #]` -/
def P15466841221198764397.Spec : Prop :=
  ∀ n, (P15466841221198764397.a n : ℤ) = A078570 (n + 1)

end A078570

/-! ## A078570.P16662647819958543584

`∑{e}[∏{p}[1+A001359(n+1), #], #]`
-/

namespace A078570.P16662647819958543584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001359 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A078570.P16662647819958543584

namespace A078570

/-- `∑{e}[∏{p}[1+A001359(n+1), #], #]` -/
def P16662647819958543584.Spec : Prop :=
  ∀ n, (P16662647819958543584.a n : ℤ) = A078570 (n + 1)

end A078570

/-! ## A078570.P2545148001242586711

`∑{p}[A006512(n+1)-1, and(1, #)!]`
-/

namespace A078570.P2545148001242586711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.land 1 p)

end

end A078570.P2545148001242586711

namespace A078570

/-- `∑{p}[A006512(n+1)-1, and(1, #)!]` -/
def P2545148001242586711.Spec : Prop :=
  ∀ n, (P2545148001242586711.a n : ℤ) = A078570 (n + 1)

end A078570

/-! ## A078570.P17853304019137337303

`∑{p}[A014574(n+1), A001222(#)]`
-/

namespace A078570.P17853304019137337303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A078570.P17853304019137337303

namespace A078570

/-- `∑{p}[A014574(n+1), A001222(#)]` -/
def P17853304019137337303.Spec : Prop :=
  ∀ n, P17853304019137337303.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P16852734410125679005

`A001222(A078579(n+1)/2)+1`
-/

namespace A078570.P16852734410125679005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A078579 (n + 1) : ℚ) / 2)).toNat + 1

end

end A078570.P16852734410125679005

namespace A078570

/-- `A001222(A078579(n+1)/2)+1` -/
def P16852734410125679005.Spec : Prop :=
  ∀ n, P16852734410125679005.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P7765779570909751725

`A008335(A029707(n+1))`
-/

namespace A078570.P7765779570909751725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008335 (A029707 (n + 1)).toNat

end

end A078570.P7765779570909751725

namespace A078570

/-- `A008335(A029707(n+1))` -/
def P7765779570909751725.Spec : Prop :=
  ∀ n, P7765779570909751725.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P13775344027507132084

`A008334(A107770(n+1))`
-/

namespace A078570.P13775344027507132084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008334 (A107770 (n + 1)).toNat

end

end A078570.P13775344027507132084

namespace A078570

/-- `A008334(A107770(n+1))` -/
def P13775344027507132084.Spec : Prop :=
  ∀ n, P13775344027507132084.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P17945574782112048131

`∑{p}[p?[A000040(n+1)-2]+1, A001222(#)]`
-/

namespace A078570.P17945574782112048131
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A078570.P17945574782112048131

namespace A078570

/-- `∑{p}[p?[A000040(n+1)-2]+1, A001222(#)]` -/
def P17945574782112048131.Spec : Prop :=
  ∀ n, P17945574782112048131.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P12510852951037198722

`A001222(A078579(n+1))`
-/

namespace A078570.P12510852951037198722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A078579 (n + 1)).toNat

end

end A078570.P12510852951037198722

namespace A078570

/-- `A001222(A078579(n+1))` -/
def P12510852951037198722.Spec : Prop :=
  ∀ n, P12510852951037198722.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P7131294193787666767

`A099812(A040040(n+1))`
-/

namespace A078570.P7131294193787666767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099812 (A040040 (n + 1)).toNat

end

end A078570.P7131294193787666767

namespace A078570

/-- `A099812(A040040(n+1))` -/
def P7131294193787666767.Spec : Prop :=
  ∀ n, P7131294193787666767.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P18235863772542196298

`A058062(A001359(n+1))`
-/

namespace A078570.P18235863772542196298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058062 (A001359 (n + 1)).toNat

end

end A078570.P18235863772542196298

namespace A078570

/-- `A058062(A001359(n+1))` -/
def P18235863772542196298.Spec : Prop :=
  ∀ n, P18235863772542196298.a n = A078570 (n + 1)

end A078570

/-! ## A078570.P10602236005686612197

`A055734(A006512(n+1))`
-/

namespace A078570.P10602236005686612197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055734 (A006512 (n + 1)).toNat

end

end A078570.P10602236005686612197

namespace A078570

/-- `A055734(A006512(n+1))` -/
def P10602236005686612197.Spec : Prop :=
  ∀ n, P10602236005686612197.a n = A078570 (n + 1)

end A078570

/-!
# A078571: Total number of prime factors of the average of n-th twin prime pair.

The programs for A078571, the canonical program `A078571.P1736636003966483613` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078571 has offset 1).

The definition of A078571 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078571.P1736636003966483613

`A001222(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078571

/-- `A001222(A014574(n+1))` -/
def P1736636003966483613.Spec : Prop :=
  ∀ n, P1736636003966483613.a n = A078571 (n + 1)

theorem P1736636003966483613.correct : P1736636003966483613.Spec := by
  intro n
  simp only [A078571, Nat.add_sub_cancel]

end A078571

/-! ## A078571.P16136485886005473222

`∑{e}[A040040(n+1), #]+1`
-/

namespace A078571.P16136485886005473222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1

end

end A078571.P16136485886005473222

namespace A078571

/-- `∑{e}[A040040(n+1), #]+1` -/
def P16136485886005473222.Spec : Prop :=
  ∀ n, (P16136485886005473222.a n : ℤ) = A078571 (n + 1)

end A078571

/-! ## A078571.P15440386451731063603

`A014574(n+1)-A176915(n+1)`
-/

namespace A078571.P15440386451731063603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1) - A176915 (n + 1)

end

end A078571.P15440386451731063603

namespace A078571

/-- `A014574(n+1)-A176915(n+1)` -/
def P15440386451731063603.Spec : Prop :=
  ∀ n, P15440386451731063603.a n = A078571 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15440386451731063603.correct : P15440386451731063603.Spec := by
  intro n
  simp only [A078571, Nat.add_sub_cancel, A078571.P15440386451731063603.a, A078571.P1736636003966483613.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014574, A014574.P4587706211531852143.a, A176915, A176915.P10687562346099040879.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A078571

/-! ## A078571.P5623036927631912648

`sqrt(A075369(n+1))-A176915(n+1)`
-/

namespace A078571.P5623036927631912648
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 1) : ℝ) - (A176915 (n + 1) : ℝ)

end

end A078571.P5623036927631912648

namespace A078571

/-- `sqrt(A075369(n+1))-A176915(n+1)` -/
def P5623036927631912648.Spec : Prop :=
  ∀ n, P5623036927631912648.a n = (A078571 (n + 1) : ℝ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5623036927631912648.correct : P5623036927631912648.Spec := by
  sequence_tactic Tactics.window7_closers_references [A078571] [A078571.P5623036927631912648.a, A078571.P1736636003966483613.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014574, A014574.P4587706211531852143.a, A075369, A075369.P17454409901209698204.a, A176915, A176915.P10687562346099040879.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a]

end A078571

/-! ## A078571.P14697295944043788073

`A006512(n+1)-(A176915(n+1)+1)`
-/

namespace A078571.P14697295944043788073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1) - (A176915 (n + 1) + 1)

end

end A078571.P14697295944043788073

namespace A078571

/-- `A006512(n+1)-(A176915(n+1)+1)` -/
def P14697295944043788073.Spec : Prop :=
  ∀ n, P14697295944043788073.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P3840303686181698060

`A144834(n+1)+2-A176915(n+1)`
-/

namespace A078571.P3840303686181698060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144834 (n + 1) + (2 - A176915 (n + 1))

end

end A078571.P3840303686181698060

namespace A078571

/-- `A144834(n+1)+2-A176915(n+1)` -/
def P3840303686181698060.Spec : Prop :=
  ∀ n, P3840303686181698060.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P6426306162553194386

`2*A040040(n+1)-A176915(n+1)`
-/

namespace A078571.P6426306162553194386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040040 (n + 1) - A176915 (n + 1)

end

end A078571.P6426306162553194386

namespace A078571

/-- `2*A040040(n+1)-A176915(n+1)` -/
def P6426306162553194386.Spec : Prop :=
  ∀ n, P6426306162553194386.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P16856608211262421594

`A054735(n+1)/2-A176915(n+1)`
-/

namespace A078571.P16856608211262421594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054735 (n + 1) : ℚ) / 2 - (A176915 (n + 1) : ℚ)

end

end A078571.P16856608211262421594

namespace A078571

/-- `A054735(n+1)/2-A176915(n+1)` -/
def P16856608211262421594.Spec : Prop :=
  ∀ n, P16856608211262421594.a n = (A078571 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16856608211262421594.correct : P16856608211262421594.Spec := by
  intro n
  simp only [A078571, Nat.add_sub_cancel, A078571.P16856608211262421594.a, A078571.P1736636003966483613.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014574, A014574.P4587706211531852143.a, A054735, A054735.P17392456198016609014.a, A176915, A176915.P10687562346099040879.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A078571

/-! ## A078571.P1112672361603197703

`A111046(n+1)/4-A176915(n+1)`
-/

namespace A078571.P1112672361603197703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111046 (n + 1) : ℚ) / 4 - (A176915 (n + 1) : ℚ)

end

end A078571.P1112672361603197703

namespace A078571

/-- `A111046(n+1)/4-A176915(n+1)` -/
def P1112672361603197703.Spec : Prop :=
  ∀ n, P1112672361603197703.a n = (A078571 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1112672361603197703.correct : P1112672361603197703.Spec := by
  intro n
  simp only [A078571, Nat.add_sub_cancel, A078571.P1112672361603197703.a, A078571.P1736636003966483613.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014574, A014574.P4587706211531852143.a, A111046, A111046.P4495621465565882332.a, A176915, A176915.P10687562346099040879.a, A054735, A054735.P17392456198016609014.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A078571

/-! ## A078571.P17239584042422318545

`floor(sqrt(A135286(n+1))-A176915(n+1))`
-/

namespace A078571.P17239584042422318545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A135286 (n + 1) : ℝ) - (A176915 (n + 1) : ℝ)⌋

end

end A078571.P17239584042422318545

namespace A078571

/-- `floor(sqrt(A135286(n+1))-A176915(n+1))` -/
def P17239584042422318545.Spec : Prop :=
  ∀ n, P17239584042422318545.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P3604407189800236921

`ceil(sqrt(A037074(n+1))-A176915(n+1))`
-/

namespace A078571.P3604407189800236921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A037074 (n + 1) : ℝ) - (A176915 (n + 1) : ℝ)⌉

end

end A078571.P3604407189800236921

namespace A078571

/-- `ceil(sqrt(A037074(n+1))-A176915(n+1))` -/
def P3604407189800236921.Spec : Prop :=
  ∀ n, P3604407189800236921.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P5795263289028084902

`∑{e}[A014574(1+n), #]`
-/

namespace A078571.P5795263289028084902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A078571.P5795263289028084902

namespace A078571

/-- `∑{e}[A014574(1+n), #]` -/
def P5795263289028084902.Spec : Prop :=
  ∀ n, (P5795263289028084902.a n : ℤ) = A078571 (n + 1)

end A078571

/-! ## A078571.P6841008477591394271

`∑{e}[sqrt(A075369(n+1)), #]`
-/

namespace A078571.P6841008477591394271
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A078571.P6841008477591394271

namespace A078571

/-- `∑{e}[sqrt(A075369(n+1)), #]` -/
def P6841008477591394271.Spec : Prop :=
  ∀ n, (P6841008477591394271.a n : ℤ) = A078571 (n + 1)

end A078571

/-! ## A078571.P16322768380172895484

`∑{e}[1+A001359(1+n), #]`
-/

namespace A078571.P16322768380172895484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001359 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A078571.P16322768380172895484

namespace A078571

/-- `∑{e}[1+A001359(1+n), #]` -/
def P16322768380172895484.Spec : Prop :=
  ∀ n, (P16322768380172895484.a n : ℤ) = A078571 (n + 1)

end A078571

/-! ## A078571.P5591320767101955059

`∑{e}[1-A006512(n+1), #]`
-/

namespace A078571.P5591320767101955059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A006512 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A078571.P5591320767101955059

namespace A078571

/-- `∑{e}[1-A006512(n+1), #]` -/
def P5591320767101955059.Spec : Prop :=
  ∀ n, (P5591320767101955059.a n : ℤ) = A078571 (n + 1)

end A078571

/-! ## A078571.P4285789136647023643

`A001222(A040040(n+1))+1`
-/

namespace A078571.P4285789136647023643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A040040 (n + 1)).toNat + 1

end

end A078571.P4285789136647023643

namespace A078571

/-- `A001222(A040040(n+1))+1` -/
def P4285789136647023643.Spec : Prop :=
  ∀ n, P4285789136647023643.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P18238390200768531500

`A001222(A054735(n+1)/4)+1`
-/

namespace A078571.P18238390200768531500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A054735 (n + 1) : ℚ) / 4)).toNat + 1

end

end A078571.P18238390200768531500

namespace A078571

/-- `A001222(A054735(n+1)/4)+1` -/
def P18238390200768531500.Spec : Prop :=
  ∀ n, P18238390200768531500.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P17996969955484654738

`A001222(A111046(n+1)/8)+1`
-/

namespace A078571.P17996969955484654738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A111046 (n + 1) : ℚ) / 8)).toNat + 1

end

end A078571.P17996969955484654738

namespace A078571

/-- `A001222(A111046(n+1)/8)+1` -/
def P17996969955484654738.Spec : Prop :=
  ∀ n, P17996969955484654738.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P8374988264897471706

`A001222((A001359(n+1)+1)/2)+1`
-/

namespace A078571.P8374988264897471706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A001359 (n + 1) + 1 : ℚ) / 2)).toNat + 1

end

end A078571.P8374988264897471706

namespace A078571

/-- `A001222((A001359(n+1)+1)/2)+1` -/
def P8374988264897471706.Spec : Prop :=
  ∀ n, P8374988264897471706.a n = A078571 (n + 1)

end A078571

/-! ## A078571.P11822834168322510456

`A001222(A120876(n+1)%A006512(n+1))+1`
-/

namespace A078571.P11822834168322510456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.tmod (A120876 (n + 1)) (A006512 (n + 1))).toNat + 1

end

end A078571.P11822834168322510456

namespace A078571

/-- `A001222(A120876(n+1)%A006512(n+1))+1` -/
def P11822834168322510456.Spec : Prop :=
  ∀ n, P11822834168322510456.a n = A078571 (n + 1)

end A078571

/-!
# A078572: The minimum exponent in prime factorization of the average of n-th twin prime pair.

The programs for A078572, the canonical program `A078572.P12682185819737863424` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078572 has offset 1).

The definition of A078572 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, A051904, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078572.P12682185819737863424

`A051904(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078572

/-- `A051904(A014574(n+1))` -/
def P12682185819737863424.Spec : Prop :=
  ∀ n, P12682185819737863424.a n = A078572 (n + 1)

theorem P12682185819737863424.correct : P12682185819737863424.Spec := by
  intro n
  simp only [A078572, Nat.add_sub_cancel]

end A078572

/-! ## A078572.P3687551414761178502

`A101873(A297749(n+2))`
-/

namespace A078572.P3687551414761178502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101873 (A297749 (n + 2)).toNat

end

end A078572.P3687551414761178502

namespace A078572

/-- `A101873(A297749(n+2))` -/
def P3687551414761178502.Spec : Prop :=
  ∀ n, P3687551414761178502.a n = A078572 (n + 1)

end A078572

/-!
# A078573: The maximum exponent in prime factorization of the average of n-th twin prime pair.

The programs for A078573, the canonical program `A078573.P930645810505514658` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078573 has offset 1).

The definition of A078573 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, A051903, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078573.P930645810505514658

`A051903(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078573

/-- `A051903(A014574(n+1))` -/
def P930645810505514658.Spec : Prop :=
  ∀ n, P930645810505514658.a n = A078573 (n + 1)

theorem P930645810505514658.correct : P930645810505514658.Spec := by
  intro n
  simp only [A078573, Nat.add_sub_cancel]

end A078573

/-! ## A078573.P15602460214737312709

`A023510(A029707(1+n))`
-/

namespace A078573.P15602460214737312709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023510 (A029707 (1 + n)).toNat

end

end A078573.P15602460214737312709

namespace A078573

/-- `A023510(A029707(1+n))` -/
def P15602460214737312709.Spec : Prop :=
  ∀ n, P15602460214737312709.a n = A078573 (n + 1)

end A078573

/-! ## A078573.P706068332168158269

`A023504(A107770(1+n))`
-/

namespace A078573.P706068332168158269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023504 (A107770 (1 + n)).toNat

end

end A078573.P706068332168158269

namespace A078573

/-- `A023504(A107770(1+n))` -/
def P706068332168158269.Spec : Prop :=
  ∀ n, P706068332168158269.a n = A078573 (n + 1)

end A078573

/-! ## A078573.P18211682742724239700

`A375040(A040040(n+1))`
-/

namespace A078573.P18211682742724239700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375040 (A040040 (n + 1)).toNat

end

end A078573.P18211682742724239700

namespace A078573

/-- `A375040(A040040(n+1))` -/
def P18211682742724239700.Spec : Prop :=
  ∀ n, P18211682742724239700.a n = A078573 (n + 1)

end A078573

/-! ## A078573.P18253394441438253406

`A334572(A006512(n+1))`
-/

namespace A078573.P18253394441438253406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334572 (A006512 (n + 1)).toNat

end

end A078573.P18253394441438253406

namespace A078573

/-- `A334572(A006512(n+1))` -/
def P18253394441438253406.Spec : Prop :=
  ∀ n, P18253394441438253406.a n = A078573 (n + 1)

end A078573

/-! ## A078573.P1828371315741207711

`A067132(p?[A008864(n+1)+1]-1)-1`
-/

namespace A078573.P1828371315741207711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1).toNat - 1

end

end A078573.P1828371315741207711

namespace A078573

/-- `A067132(p?[A008864(n+1)+1]-1)-1` -/
def P1828371315741207711.Spec : Prop :=
  ∀ n, P1828371315741207711.a n = A078573 (n + 1)

end A078573

/-! ## A078573.P6391812567265045229

`A067132(p?[A000040(n+1)-2]+1)-1`
-/

namespace A078573.P6391812567265045229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat - 1

end

end A078573.P6391812567265045229

namespace A078573

/-- `A067132(p?[A000040(n+1)-2]+1)-1` -/
def P6391812567265045229.Spec : Prop :=
  ∀ n, P6391812567265045229.a n = A078573 (n + 1)

end A078573

/-! ## A078573.P6341619905075920394

`A324912(A167777(n+2))`
-/

namespace A078573.P6341619905075920394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324912 (A167777 (n + 2)).toNat

end

end A078573.P6341619905075920394

namespace A078573

/-- `A324912(A167777(n+2))` -/
def P6341619905075920394.Spec : Prop :=
  ∀ n, P6341619905075920394.a n = A078573 (n + 1)

end A078573

/-!
# A078574: Number of divisors of the average of n-th twin prime pair.

The programs for A078574, the canonical program `A078574.P14179404823940370907` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078574 has offset 1).

The definition of A078574 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078574.P14179404823940370907

`A000005(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078574

/-- `A000005(A014574(n+1))` -/
def P14179404823940370907.Spec : Prop :=
  ∀ n, P14179404823940370907.a n = A078574 (n + 1)

theorem P14179404823940370907.correct : P14179404823940370907.Spec := by
  intro n
  simp only [A078574, Nat.add_sub_cancel]

end A078574

/-! ## A078574.P14526319129485008782

`∏{e}[A014574(n+1), #+1]`
-/

namespace A078574.P14526319129485008782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A078574.P14526319129485008782

namespace A078574

/-- `∏{e}[A014574(n+1), #+1]` -/
def P14526319129485008782.Spec : Prop :=
  ∀ n, (P14526319129485008782.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P11613116180797741351

`∏{e}[1+A001359(n+1), #+1]`
-/

namespace A078574.P11613116180797741351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001359 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A078574.P11613116180797741351

namespace A078574

/-- `∏{e}[1+A001359(n+1), #+1]` -/
def P11613116180797741351.Spec : Prop :=
  ∀ n, (P11613116180797741351.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P11043044032632696809

`∏{e}[1-A006512(n+1), #+1]`
-/

namespace A078574.P11043044032632696809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A006512 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A078574.P11043044032632696809

namespace A078574

/-- `∏{e}[1-A006512(n+1), #+1]` -/
def P11043044032632696809.Spec : Prop :=
  ∀ n, (P11043044032632696809.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P15483714756986748719

`∏{e}[A111046(n+1)/4, #+1]`
-/

namespace A078574.P15483714756986748719
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111046 (n + 1) : ℚ) / 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p + 1)

end

end A078574.P15483714756986748719

namespace A078574

/-- `∏{e}[A111046(n+1)/4, #+1]` -/
def P15483714756986748719.Spec : Prop :=
  ∀ n, (P15483714756986748719.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P14154700925500083738

`∏{e}[ceil(sqrt(A037074(n+1))), #+1]`
-/

namespace A078574.P14154700925500083738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A037074 (n + 1) : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A078574.P14154700925500083738

namespace A078574

/-- `∏{e}[ceil(sqrt(A037074(n+1))), #+1]` -/
def P14154700925500083738.Spec : Prop :=
  ∀ n, (P14154700925500083738.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P13544065318114590548

`∏{e}[ceil(sqrt(A120875(n+1))), #+1]`
-/

namespace A078574.P13544065318114590548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A120875 (n + 1) : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A078574.P13544065318114590548

namespace A078574

/-- `∏{e}[ceil(sqrt(A120875(n+1))), #+1]` -/
def P13544065318114590548.Spec : Prop :=
  ∀ n, (P13544065318114590548.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P15819041344672386570

`∏{e}[A108605(n+1)/2+1, #+1]`
-/

namespace A078574.P15819041344672386570
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108605 (n + 1) : ℚ) / 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p + 1)

end

end A078574.P15819041344672386570

namespace A078574

/-- `∏{e}[A108605(n+1)/2+1, #+1]` -/
def P15819041344672386570.Spec : Prop :=
  ∀ n, (P15819041344672386570.a n : ℤ) = A078574 (n + 1)

end A078574

/-! ## A078574.P16863146215076123993

`A099777(A040040(n+1))`
-/

namespace A078574.P16863146215076123993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099777 (A040040 (n + 1)).toNat

end

end A078574.P16863146215076123993

namespace A078574

/-- `A099777(A040040(n+1))` -/
def P16863146215076123993.Spec : Prop :=
  ∀ n, P16863146215076123993.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P16523390294699024739

`A008329(A029707(n+1))`
-/

namespace A078574.P16523390294699024739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008329 (A029707 (n + 1)).toNat

end

end A078574.P16523390294699024739

namespace A078574

/-- `A008329(A029707(n+1))` -/
def P16523390294699024739.Spec : Prop :=
  ∀ n, P16523390294699024739.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P2932802515511419037

`A008328(A107770(n+1))`
-/

namespace A078574.P2932802515511419037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008328 (A107770 (n + 1)).toNat

end

end A078574.P2932802515511419037

namespace A078574

/-- `A008328(A107770(n+1))` -/
def P2932802515511419037.Spec : Prop :=
  ∀ n, P2932802515511419037.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P17626820199338900078

`A078809(A155752(n+1))`
-/

namespace A078574.P17626820199338900078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078809 (A155752 (n + 1)).toNat

end

end A078574.P17626820199338900078

namespace A078574

/-- `A078809(A155752(n+1))` -/
def P17626820199338900078.Spec : Prop :=
  ∀ n, P17626820199338900078.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P6205997127683046587

`A073809(A124588(n+2))`
-/

namespace A078574.P6205997127683046587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073809 (A124588 (n + 2)).toNat

end

end A078574.P6205997127683046587

namespace A078574

/-- `A073809(A124588(n+2))` -/
def P6205997127683046587.Spec : Prop :=
  ∀ n, P6205997127683046587.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P10932048649623061850

`A062068(A001359(n+1))`
-/

namespace A078574.P10932048649623061850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062068 (A001359 (n + 1)).toNat

end

end A078574.P10932048649623061850

namespace A078574

/-- `A062068(A001359(n+1))` -/
def P10932048649623061850.Spec : Prop :=
  ∀ n, P10932048649623061850.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P14054484870804827651

`A062821(A006512(n+1))`
-/

namespace A078574.P14054484870804827651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062821 (A006512 (n + 1)).toNat

end

end A078574.P14054484870804827651

namespace A078574

/-- `A062821(A006512(n+1))` -/
def P14054484870804827651.Spec : Prop :=
  ∀ n, P14054484870804827651.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P13304197095224956569

`A066800(A094743(n+2))`
-/

namespace A078574.P13304197095224956569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066800 (A094743 (n + 2)).toNat

end

end A078574.P13304197095224956569

namespace A078574

/-- `A066800(A094743(n+2))` -/
def P13304197095224956569.Spec : Prop :=
  ∀ n, P13304197095224956569.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P3036630913642190749

`A274010(A014574(n+1)+1)`
-/

namespace A078574.P3036630913642190749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274010 (A014574 (n + 1) + 1).toNat

end

end A078574.P3036630913642190749

namespace A078574

/-- `A274010(A014574(n+1)+1)` -/
def P3036630913642190749.Spec : Prop :=
  ∀ n, P3036630913642190749.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P12940508914465657246

`A069157(A054735(n+1))`
-/

namespace A078574.P12940508914465657246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069157 (A054735 (n + 1)).toNat

end

end A078574.P12940508914465657246

namespace A078574

/-- `A069157(A054735(n+1))` -/
def P12940508914465657246.Spec : Prop :=
  ∀ n, P12940508914465657246.a n = A078574 (n + 1)

end A078574

/-! ## A078574.P8006740957296208239

`A066589(A067829(n+2))`
-/

namespace A078574.P8006740957296208239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066589 (A067829 (n + 2)).toNat

end

end A078574.P8006740957296208239

namespace A078574

/-- `A066589(A067829(n+2))` -/
def P8006740957296208239.Spec : Prop :=
  ∀ n, P8006740957296208239.a n = A078574 (n + 1)

end A078574

/-!
# A078575: Sum of divisors of the average of n-th twin prime pair.

The programs for A078575, the canonical program `A078575.P13635635749802338245` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078575 has offset 1).

The definition of A078575 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078575.P13635635749802338245

`A000203(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078575

/-- `A000203(A014574(n+1))` -/
def P13635635749802338245.Spec : Prop :=
  ∀ n, P13635635749802338245.a n = A078575 (n + 1)

theorem P13635635749802338245.correct : P13635635749802338245.Spec := by
  intro n
  simp only [A078575, Nat.add_sub_cancel]

end A078575

/-! ## A078575.P8760985075799519927

`∑{d}[A014574(1+n), #]`
-/

namespace A078575.P8760985075799519927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078575.P8760985075799519927

namespace A078575

/-- `∑{d}[A014574(1+n), #]` -/
def P8760985075799519927.Spec : Prop :=
  ∀ n, (P8760985075799519927.a n : ℤ) = A078575 (n + 1)

end A078575

/-! ## A078575.P9105052833673596945

`∑{d}[sqrt(A075369(n+1)), #]`
-/

namespace A078575.P9105052833673596945
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A078575.P9105052833673596945

namespace A078575

/-- `∑{d}[sqrt(A075369(n+1)), #]` -/
def P9105052833673596945.Spec : Prop :=
  ∀ n, (P9105052833673596945.a n : ℤ) = A078575 (n + 1)

end A078575

/-! ## A078575.P946042148489435636

`∑{d}[1+A001359(1+n), #]`
-/

namespace A078575.P946042148489435636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001359 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078575.P946042148489435636

namespace A078575

/-- `∑{d}[1+A001359(1+n), #]` -/
def P946042148489435636.Spec : Prop :=
  ∀ n, (P946042148489435636.a n : ℤ) = A078575 (n + 1)

end A078575

/-! ## A078575.P4276942729165044018

`∑{d}[1-A006512(n+1), #]`
-/

namespace A078575.P4276942729165044018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A006512 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078575.P4276942729165044018

namespace A078575

/-- `∑{d}[1-A006512(n+1), #]` -/
def P4276942729165044018.Spec : Prop :=
  ∀ n, (P4276942729165044018.a n : ℤ) = A078575 (n + 1)

end A078575

/-! ## A078575.P3752650793888339860

`∑{d}[floor(sqrt(A037074(n+1)))+1, #]`
-/

namespace A078575.P3752650793888339860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A037074 (n + 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078575.P3752650793888339860

namespace A078575

/-- `∑{d}[floor(sqrt(A037074(n+1)))+1, #]` -/
def P3752650793888339860.Spec : Prop :=
  ∀ n, (P3752650793888339860.a n : ℤ) = A078575 (n + 1)

end A078575

/-! ## A078575.P11928770234225979887

`A008333(A029707(n+1))`
-/

namespace A078575.P11928770234225979887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008333 (A029707 (n + 1)).toNat

end

end A078575.P11928770234225979887

namespace A078575

/-- `A008333(A029707(n+1))` -/
def P11928770234225979887.Spec : Prop :=
  ∀ n, P11928770234225979887.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P983300444621837644

`A008332(A107770(n+1))`
-/

namespace A078575.P983300444621837644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008332 (A107770 (n + 1)).toNat

end

end A078575.P983300444621837644

namespace A078575

/-- `A008332(A107770(n+1))` -/
def P983300444621837644.Spec : Prop :=
  ∀ n, P983300444621837644.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P10674288651625202841

`A078835(A155752(n+1))`
-/

namespace A078575.P10674288651625202841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078835 (A155752 (n + 1)).toNat

end

end A078575.P10674288651625202841

namespace A078575

/-- `A078835(A155752(n+1))` -/
def P10674288651625202841.Spec : Prop :=
  ∀ n, P10674288651625202841.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P8019261214574997874

`A062731(A040040(n+1))`
-/

namespace A078575.P8019261214574997874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (A040040 (n + 1)).toNat

end

end A078575.P8019261214574997874

namespace A078575

/-- `A062731(A040040(n+1))` -/
def P8019261214574997874.Spec : Prop :=
  ∀ n, P8019261214574997874.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P1534363273333310785

`A247954(A168497(n+2))`
-/

namespace A078575.P1534363273333310785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247954 (A168497 (n + 2)).toNat

end

end A078575.P1534363273333310785

namespace A078575

/-- `A247954(A168497(n+2))` -/
def P1534363273333310785.Spec : Prop :=
  ∀ n, P1534363273333310785.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P11885212551999506662

`A073255(A169643(n+1))`
-/

namespace A078575.P11885212551999506662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073255 (A169643 (n + 1)).toNat

end

end A078575.P11885212551999506662

namespace A078575

/-- `A073255(A169643(n+1))` -/
def P11885212551999506662.Spec : Prop :=
  ∀ n, P11885212551999506662.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P3199688351275621879

`A051027(A001359(n+1))`
-/

namespace A078575.P3199688351275621879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (A001359 (n + 1)).toNat

end

end A078575.P3199688351275621879

namespace A078575

/-- `A051027(A001359(n+1))` -/
def P3199688351275621879.Spec : Prop :=
  ∀ n, P3199688351275621879.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P17363506582733183466

`A062402(A006512(n+1))`
-/

namespace A078575.P17363506582733183466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062402 (A006512 (n + 1)).toNat

end

end A078575.P17363506582733183466

namespace A078575

/-- `A062402(A006512(n+1))` -/
def P17363506582733183466.Spec : Prop :=
  ∀ n, P17363506582733183466.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P2126853595877492165

`A245092(A082496(n+1))`
-/

namespace A078575.P2126853595877492165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A082496 (n + 1)).toNat

end

end A078575.P2126853595877492165

namespace A078575

/-- `A245092(A082496(n+1))` -/
def P2126853595877492165.Spec : Prop :=
  ∀ n, P2126853595877492165.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P11910109151797745560

`A318059(A124588(n+2))`
-/

namespace A078575.P11910109151797745560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318059 (A124588 (n + 2)).toNat

end

end A078575.P11910109151797745560

namespace A078575

/-- `A318059(A124588(n+2))` -/
def P11910109151797745560.Spec : Prop :=
  ∀ n, P11910109151797745560.a n = A078575 (n + 1)

end A078575

/-! ## A078575.P17139791249538147018

`A326065(A054735(n+1))`
-/

namespace A078575.P17139791249538147018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326065 (A054735 (n + 1)).toNat

end

end A078575.P17139791249538147018

namespace A078575

/-- `A326065(A054735(n+1))` -/
def P17139791249538147018.Spec : Prop :=
  ∀ n, P17139791249538147018.a n = A078575 (n + 1)

end A078575

/-!
# A078576: Sum of distinct prime factors of the average of n-th twin prime pair.

The programs for A078576, the canonical program `A078576.P9951242192980910513` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078576 has offset 1).

The definition of A078576 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078576.P9951242192980910513

`A008472(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078576

/-- `A008472(A014574(n+1))` -/
def P9951242192980910513.Spec : Prop :=
  ∀ n, P9951242192980910513.a n = A078576 (n + 1)

theorem P9951242192980910513.correct : P9951242192980910513.Spec := by
  intro n
  simp only [A078576, Nat.add_sub_cancel]

end A078576

/-! ## A078576.P16607121535011149499

`∑{p}[A014574(1+n), #]`
-/

namespace A078576.P16607121535011149499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P16607121535011149499

namespace A078576

/-- `∑{p}[A014574(1+n), #]` -/
def P16607121535011149499.Spec : Prop :=
  ∀ n, (P16607121535011149499.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P4894659534775646836

`∑{p}[A078579(1+n), #]`
-/

namespace A078576.P4894659534775646836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078579 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P4894659534775646836

namespace A078576

/-- `∑{p}[A078579(1+n), #]` -/
def P4894659534775646836.Spec : Prop :=
  ∀ n, (P4894659534775646836.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P3586975577538650452

`∑{p}[sqrt(A075369(n+1)), #]`
-/

namespace A078576.P3586975577538650452
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A078576.P3586975577538650452

namespace A078576

/-- `∑{p}[sqrt(A075369(n+1)), #]` -/
def P3586975577538650452.Spec : Prop :=
  ∀ n, (P3586975577538650452.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P342434064676955369

`∑{p}[A001359(n+1)+1, #]`
-/

namespace A078576.P342434064676955369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P342434064676955369

namespace A078576

/-- `∑{p}[A001359(n+1)+1, #]` -/
def P342434064676955369.Spec : Prop :=
  ∀ n, (P342434064676955369.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P281046079928603527

`∑{p}[1-A006512(n+1), #]`
-/

namespace A078576.P281046079928603527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A006512 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P281046079928603527

namespace A078576

/-- `∑{p}[1-A006512(n+1), #]` -/
def P281046079928603527.Spec : Prop :=
  ∀ n, (P281046079928603527.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P4249524949435981142

`∑{p}[1-A001097(2*n+1), #]`
-/

namespace A078576.P4249524949435981142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001097 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P4249524949435981142

namespace A078576

/-- `∑{p}[1-A001097(2*n+1), #]` -/
def P4249524949435981142.Spec : Prop :=
  ∀ n, (P4249524949435981142.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P349461435341974115

`∑{p}[A054735(1+n), #]`
-/

namespace A078576.P349461435341974115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P349461435341974115

namespace A078576

/-- `∑{p}[A054735(1+n), #]` -/
def P349461435341974115.Spec : Prop :=
  ∀ n, (P349461435341974115.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P10734287458895042951

`∑{p}[A108605(n+1)+2, #]`
-/

namespace A078576.P10734287458895042951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108605 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P10734287458895042951

namespace A078576

/-- `∑{p}[A108605(n+1)+2, #]` -/
def P10734287458895042951.Spec : Prop :=
  ∀ n, (P10734287458895042951.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P14037544780429923256

`∑{p}[A096281(2*n+1), #]`
-/

namespace A078576.P14037544780429923256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096281 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P14037544780429923256

namespace A078576

/-- `∑{p}[A096281(2*n+1), #]` -/
def P14037544780429923256.Spec : Prop :=
  ∀ n, (P14037544780429923256.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P9041197702184559850

`∑{p}[A111046(n+1), #]`
-/

namespace A078576.P9041197702184559850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111046 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P9041197702184559850

namespace A078576

/-- `∑{p}[A111046(n+1), #]` -/
def P9041197702184559850.Spec : Prop :=
  ∀ n, (P9041197702184559850.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P13952817307368826728

`A001414(A078579(n+1)/2)+2`
-/

namespace A078576.P13952817307368826728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (SequenceMachineLib.roundAway ((A078579 (n + 1) : ℚ) / 2)).toNat + 2

end

end A078576.P13952817307368826728

namespace A078576

/-- `A001414(A078579(n+1)/2)+2` -/
def P13952817307368826728.Spec : Prop :=
  ∀ n, P13952817307368826728.a n = A078576 (n + 1)

end A078576

/-! ## A078576.P13087165291538442977

`∑{p}[p?[A040976(n+1)]+1, #]`
-/

namespace A078576.P13087165291538442977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P13087165291538442977

namespace A078576

/-- `∑{p}[p?[A040976(n+1)]+1, #]` -/
def P13087165291538442977.Spec : Prop :=
  ∀ n, (P13087165291538442977.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P4344268246562195069

`∑{p}[p?[A000040(n+1)+2]-1, #]`
-/

namespace A078576.P4344268246562195069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078576.P4344268246562195069

namespace A078576

/-- `∑{p}[p?[A000040(n+1)+2]-1, #]` -/
def P4344268246562195069.Spec : Prop :=
  ∀ n, (P4344268246562195069.a n : ℤ) = A078576 (n + 1)

end A078576

/-! ## A078576.P2344032804480496720

`A023513(A029707(n+1))`
-/

namespace A078576.P2344032804480496720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023513 (A029707 (n + 1)).toNat

end

end A078576.P2344032804480496720

namespace A078576

/-- `A023513(A029707(n+1))` -/
def P2344032804480496720.Spec : Prop :=
  ∀ n, P2344032804480496720.a n = A078576 (n + 1)

end A078576

/-! ## A078576.P7026947172218148587

`A023507(A107770(n+1))`
-/

namespace A078576.P7026947172218148587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023507 (A107770 (n + 1)).toNat

end

end A078576.P7026947172218148587

namespace A078576

/-- `A023507(A107770(n+1))` -/
def P7026947172218148587.Spec : Prop :=
  ∀ n, P7026947172218148587.a n = A078576 (n + 1)

end A078576

/-! ## A078576.P9935215535997188065

`A001414(A078579(n+1))`
-/

namespace A078576.P9935215535997188065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A078579 (n + 1)).toNat

end

end A078576.P9935215535997188065

namespace A078576

/-- `A001414(A078579(n+1))` -/
def P9935215535997188065.Spec : Prop :=
  ∀ n, P9935215535997188065.a n = A078576 (n + 1)

end A078576

/-! ## A078576.P15506415807898544631

`A100030(A040040(n+1))`
-/

namespace A078576.P15506415807898544631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100030 (A040040 (n + 1)).toNat

end

end A078576.P15506415807898544631

namespace A078576

/-- `A100030(A040040(n+1))` -/
def P15506415807898544631.Spec : Prop :=
  ∀ n, P15506415807898544631.a n = A078576 (n + 1)

end A078576

/-! ## A078576.P6125523659829068943

`A080649(A001359(n+1))`
-/

namespace A078576.P6125523659829068943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080649 (A001359 (n + 1)).toNat

end

end A078576.P6125523659829068943

namespace A078576

/-- `A080649(A001359(n+1))` -/
def P6125523659829068943.Spec : Prop :=
  ∀ n, P6125523659829068943.a n = A078576 (n + 1)

end A078576

/-! ## A078576.P1654737730242652444

`A080647(A006512(n+1))`
-/

namespace A078576.P1654737730242652444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080647 (A006512 (n + 1)).toNat

end

end A078576.P1654737730242652444

namespace A078576

/-- `A080647(A006512(n+1))` -/
def P1654737730242652444.Spec : Prop :=
  ∀ n, P1654737730242652444.a n = A078576 (n + 1)

end A078576

/-!
# A078577: Sum of all prime factors of the average of n-th twin prime pair.

The programs for A078577, the canonical program `A078577.P4951498025031175163` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078577 has offset 1).

The definition of A078577 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078577.P4951498025031175163

`A001414(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078577

/-- `A001414(A014574(n+1))` -/
def P4951498025031175163.Spec : Prop :=
  ∀ n, P4951498025031175163.a n = A078577 (n + 1)

theorem P4951498025031175163.correct : P4951498025031175163.Spec := by
  intro n
  simp only [A078577, Nat.add_sub_cancel]

end A078577

/-! ## A078577.P3625089256956361524

`A001414(A040040(n+1))+2`
-/

namespace A078577.P3625089256956361524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A040040 (n + 1)).toNat + 2

end

end A078577.P3625089256956361524

namespace A078577

/-- `A001414(A040040(n+1))+2` -/
def P3625089256956361524.Spec : Prop :=
  ∀ n, P3625089256956361524.a n = A078577 (n + 1)

end A078577

/-! ## A078577.P5113702176022864024

`A210934(A029707(1+n))`
-/

namespace A078577.P5113702176022864024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210934 (A029707 (1 + n)).toNat

end

end A078577.P5113702176022864024

namespace A078577

/-- `A210934(A029707(1+n))` -/
def P5113702176022864024.Spec : Prop :=
  ∀ n, P5113702176022864024.a n = A078577 (n + 1)

end A078577

/-! ## A078577.P1841040031064626698

`A210936(A107770(n+1))`
-/

namespace A078577.P1841040031064626698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210936 (A107770 (n + 1)).toNat

end

end A078577.P1841040031064626698

namespace A078577

/-- `A210936(A107770(n+1))` -/
def P1841040031064626698.Spec : Prop :=
  ∀ n, P1841040031064626698.a n = A078577 (n + 1)

end A078577

/-! ## A078577.P1026943725840758833

`A001414(A108605(n+1)+2)-2`
-/

namespace A078577.P1026943725840758833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A108605 (n + 1) + 2).toNat - 2

end

end A078577.P1026943725840758833

namespace A078577

/-- `A001414(A108605(n+1)+2)-2` -/
def P1026943725840758833.Spec : Prop :=
  ∀ n, P1026943725840758833.a n = A078577 (n + 1)

end A078577

/-! ## A078577.P8376709378368978333

`A100006(A040040(n+1))`
-/

namespace A078577.P8376709378368978333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100006 (A040040 (n + 1)).toNat

end

end A078577.P8376709378368978333

namespace A078577

/-- `A100006(A040040(n+1))` -/
def P8376709378368978333.Spec : Prop :=
  ∀ n, P8376709378368978333.a n = A078577 (n + 1)

end A078577

/-! ## A078577.P11959080891445461878

`A046343(A169643(n+1))`
-/

namespace A078577.P11959080891445461878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046343 (A169643 (n + 1)).toNat

end

end A078577.P11959080891445461878

namespace A078577

/-- `A046343(A169643(n+1))` -/
def P11959080891445461878.Spec : Prop :=
  ∀ n, P11959080891445461878.a n = A078577 (n + 1)

end A078577

/-! ## A078577.P7496858415006764657

`A107463(A167777(n+2))`
-/

namespace A078577.P7496858415006764657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (A167777 (n + 2)).toNat

end

end A078577.P7496858415006764657

namespace A078577

/-- `A107463(A167777(n+2))` -/
def P7496858415006764657.Spec : Prop :=
  ∀ n, P7496858415006764657.a n = A078577 (n + 1)

end A078577

/-!
# A078578: Euler's totient of the average of n-th twin prime pair.

The programs for A078578, the canonical program `A078578.P9085346359755394727` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078578 has offset 1).

The definition of A078578 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078578.P9085346359755394727

`A000010(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078578

/-- `A000010(A014574(n+1))` -/
def P9085346359755394727.Spec : Prop :=
  ∀ n, P9085346359755394727.a n = A078578 (n + 1)

theorem P9085346359755394727.correct : P9085346359755394727.Spec := by
  intro n
  simp only [A078578, Nat.add_sub_cancel]

end A078578

/-! ## A078578.P3670470547124233951

`A062570(A040040(1+n))`
-/

namespace A078578.P3670470547124233951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (A040040 (1 + n)).toNat

end

end A078578.P3670470547124233951

namespace A078578

/-- `A062570(A040040(1+n))` -/
def P3670470547124233951.Spec : Prop :=
  ∀ n, P3670470547124233951.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P7242292266660320006

`A008331(A029707(1+n))`
-/

namespace A078578.P7242292266660320006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008331 (A029707 (1 + n)).toNat

end

end A078578.P7242292266660320006

namespace A078578

/-- `A008331(A029707(1+n))` -/
def P7242292266660320006.Spec : Prop :=
  ∀ n, P7242292266660320006.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P12193884141751290804

`A008330(A107770(n+1))`
-/

namespace A078578.P12193884141751290804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008330 (A107770 (n + 1)).toNat

end

end A078578.P12193884141751290804

namespace A078578

/-- `A008330(A107770(n+1))` -/
def P12193884141751290804.Spec : Prop :=
  ∀ n, P12193884141751290804.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P17025702944251058811

`A353752(A111166(n+1))`
-/

namespace A078578.P17025702944251058811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353752 (A111166 (n + 1)).toNat

end

end A078578.P17025702944251058811

namespace A078578

/-- `A353752(A111166(n+1))` -/
def P17025702944251058811.Spec : Prop :=
  ∀ n, P17025702944251058811.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P9287700349234769954

`A295312(A124588(n+2))`
-/

namespace A078578.P9287700349234769954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295312 (A124588 (n + 2)).toNat

end

end A078578.P9287700349234769954

namespace A078578

/-- `A295312(A124588(n+2))` -/
def P9287700349234769954.Spec : Prop :=
  ∀ n, P9287700349234769954.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P1123025783282376700

`A073256(A169643(n+1))`
-/

namespace A078578.P1123025783282376700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073256 (A169643 (n + 1)).toNat

end

end A078578.P1123025783282376700

namespace A078578

/-- `A073256(A169643(n+1))` -/
def P1123025783282376700.Spec : Prop :=
  ∀ n, P1123025783282376700.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P5578714842884020123

`A353767(A088175(n+1))`
-/

namespace A078578.P5578714842884020123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353767 (A088175 (n + 1)).toNat

end

end A078578.P5578714842884020123

namespace A078578

/-- `A353767(A088175(n+1))` -/
def P5578714842884020123.Spec : Prop :=
  ∀ n, P5578714842884020123.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P5283747422656407263

`A010554(A006512(n+1))`
-/

namespace A078578.P5283747422656407263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010554 (A006512 (n + 1)).toNat

end

end A078578.P5283747422656407263

namespace A078578

/-- `A010554(A006512(n+1))` -/
def P5283747422656407263.Spec : Prop :=
  ∀ n, P5283747422656407263.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P16637675157819721244

`A062401(A001359(n+1))`
-/

namespace A078578.P16637675157819721244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062401 (A001359 (n + 1)).toNat

end

end A078578.P16637675157819721244

namespace A078578

/-- `A062401(A001359(n+1))` -/
def P16637675157819721244.Spec : Prop :=
  ∀ n, P16637675157819721244.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P49395767060376300

`A216475(A144834(n+1))`
-/

namespace A078578.P49395767060376300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216475 (A144834 (n + 1)).toNat

end

end A078578.P49395767060376300

namespace A078578

/-- `A216475(A144834(n+1))` -/
def P49395767060376300.Spec : Prop :=
  ∀ n, P49395767060376300.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P6562387860562415116

`A027413(A067829(n+2))`
-/

namespace A078578.P6562387860562415116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027413 (A067829 (n + 2)).toNat

end

end A078578.P6562387860562415116

namespace A078578

/-- `A027413(A067829(n+2))` -/
def P6562387860562415116.Spec : Prop :=
  ∀ n, P6562387860562415116.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P14821618078421138117

`A046144(A094743(n+2))`
-/

namespace A078578.P14821618078421138117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046144 (A094743 (n + 2)).toNat

end

end A078578.P14821618078421138117

namespace A078578

/-- `A046144(A094743(n+2))` -/
def P14821618078421138117.Spec : Prop :=
  ∀ n, P14821618078421138117.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P4726145193665620812

`A348045(A176810(n+1)-2)`
-/

namespace A078578.P4726145193665620812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348045 (A176810 (n + 1) - 2).toNat

end

end A078578.P4726145193665620812

namespace A078578

/-- `A348045(A176810(n+1)-2)` -/
def P4726145193665620812.Spec : Prop :=
  ∀ n, P4726145193665620812.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P5295249997240028714

`A023022(A054735(n+1))`
-/

namespace A078578.P5295249997240028714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (A054735 (n + 1)).toNat

end

end A078578.P5295249997240028714

namespace A078578

/-- `A023022(A054735(n+1))` -/
def P5295249997240028714.Spec : Prop :=
  ∀ n, P5295249997240028714.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P2775402876317476731

`A067541(A082496(n+1))`
-/

namespace A078578.P2775402876317476731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067541 (A082496 (n + 1)).toNat

end

end A078578.P2775402876317476731

namespace A078578

/-- `A067541(A082496(n+1))` -/
def P2775402876317476731.Spec : Prop :=
  ∀ n, P2775402876317476731.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P15317818250486738483

`A054571(A108605(n+1))`
-/

namespace A078578.P15317818250486738483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054571 (A108605 (n + 1)).toNat

end

end A078578.P15317818250486738483

namespace A078578

/-- `A054571(A108605(n+1))` -/
def P15317818250486738483.Spec : Prop :=
  ∀ n, P15317818250486738483.a n = A078578 (n + 1)

end A078578

/-! ## A078578.P14511563592810313065

`A326305(A176810(n+1)-2)`
-/

namespace A078578.P14511563592810313065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326305 (A176810 (n + 1) - 2).toNat

end

end A078578.P14511563592810313065

namespace A078578

/-- `A326305(A176810(n+1)-2)` -/
def P14511563592810313065.Spec : Prop :=
  ∀ n, P14511563592810313065.a n = A078578 (n + 1)

end A078578

/-!
# A078579: Squarefree kernel of the average of n-th twin prime pair.

The programs for A078579, the canonical program `A078579.P13520828778632311138` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078579 has offset 1).

The definition of A078579 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078579.P13520828778632311138

`A007947(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078579

/-- `A007947(A014574(n+1))` -/
def P13520828778632311138.Spec : Prop :=
  ∀ n, P13520828778632311138.a n = A078579 (n + 1)

theorem P13520828778632311138.correct : P13520828778632311138.Spec := by
  intro n
  simp only [A078579, Nat.add_sub_cancel]

end A078579

/-! ## A078579.P11035425488103050997

`∏{p}[A014574(1+n), #]`
-/

namespace A078579.P11035425488103050997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P11035425488103050997

namespace A078579

/-- `∏{p}[A014574(1+n), #]` -/
def P11035425488103050997.Spec : Prop :=
  ∀ n, (P11035425488103050997.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P13282422825480610841

`∏{p}[sqrt(A075369(1+n)), #]`
-/

namespace A078579.P13282422825480610841
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (1 + n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A078579.P13282422825480610841

namespace A078579

/-- `∏{p}[sqrt(A075369(1+n)), #]` -/
def P13282422825480610841.Spec : Prop :=
  ∀ n, (P13282422825480610841.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P4053668714475000371

`∏{p}[A001359(n+1)+1, #]`
-/

namespace A078579.P4053668714475000371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P4053668714475000371

namespace A078579

/-- `∏{p}[A001359(n+1)+1, #]` -/
def P4053668714475000371.Spec : Prop :=
  ∀ n, (P4053668714475000371.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P8391562327046224651

`∏{p}[1-A006512(n+1), #]`
-/

namespace A078579.P8391562327046224651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A006512 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P8391562327046224651

namespace A078579

/-- `∏{p}[1-A006512(n+1), #]` -/
def P8391562327046224651.Spec : Prop :=
  ∀ n, (P8391562327046224651.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P6850710863807612005

`∏{p}[A144834(n+1)+2, #]`
-/

namespace A078579.P6850710863807612005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144834 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P6850710863807612005

namespace A078579

/-- `∏{p}[A144834(n+1)+2, #]` -/
def P6850710863807612005.Spec : Prop :=
  ∀ n, (P6850710863807612005.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P11347777524549275805

`∏{p}[2*A040040(n+1), #]`
-/

namespace A078579.P11347777524549275805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P11347777524549275805

namespace A078579

/-- `∏{p}[2*A040040(n+1), #]` -/
def P11347777524549275805.Spec : Prop :=
  ∀ n, (P11347777524549275805.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P9090725424891856115

`∏{p}[1-A171821(2*(n+1)), #]`
-/

namespace A078579.P9090725424891856115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A171821 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P9090725424891856115

namespace A078579

/-- `∏{p}[1-A171821(2*(n+1)), #]` -/
def P9090725424891856115.Spec : Prop :=
  ∀ n, (P9090725424891856115.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P5092488780543726565

`∏{p}[A054735(1+n), #]`
-/

namespace A078579.P5092488780543726565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P5092488780543726565

namespace A078579

/-- `∏{p}[A054735(1+n), #]` -/
def P5092488780543726565.Spec : Prop :=
  ∀ n, (P5092488780543726565.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P1078016411294509394

`∏{p}[A108605(n+1)+2, #]`
-/

namespace A078579.P1078016411294509394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108605 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P1078016411294509394

namespace A078579

/-- `∏{p}[A108605(n+1)+2, #]` -/
def P1078016411294509394.Spec : Prop :=
  ∀ n, (P1078016411294509394.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P11064383413081204237

`∏{p}[A096281(2*n+1), #]`
-/

namespace A078579.P11064383413081204237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096281 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P11064383413081204237

namespace A078579

/-- `∏{p}[A096281(2*n+1), #]` -/
def P11064383413081204237.Spec : Prop :=
  ∀ n, (P11064383413081204237.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P223104911595063469

`∏{p}[A111046(n+1), #]`
-/

namespace A078579.P223104911595063469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111046 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P223104911595063469

namespace A078579

/-- `∏{p}[A111046(n+1), #]` -/
def P223104911595063469.Spec : Prop :=
  ∀ n, (P223104911595063469.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P9360932266897182209

`∏{p}[p?[abs(2-A000040(n+1))]+1, #]`
-/

namespace A078579.P9360932266897182209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A000040 (n + 1)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A078579.P9360932266897182209

namespace A078579

/-- `∏{p}[p?[abs(2-A000040(n+1))]+1, #]` -/
def P9360932266897182209.Spec : Prop :=
  ∀ n, (P9360932266897182209.a n : ℤ) = A078579 (n + 1)

end A078579

/-! ## A078579.P10204039715163357496

`A077066(A029707(n+1))`
-/

namespace A078579.P10204039715163357496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077066 (A029707 (n + 1)).toNat

end

end A078579.P10204039715163357496

namespace A078579

/-- `A077066(A029707(n+1))` -/
def P10204039715163357496.Spec : Prop :=
  ∀ n, P10204039715163357496.a n = A078579 (n + 1)

end A078579

/-! ## A078579.P3636713025618763122

`A077063(A107770(n+1))`
-/

namespace A078579.P3636713025618763122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077063 (A107770 (n + 1)).toNat

end

end A078579.P3636713025618763122

namespace A078579

/-- `A077063(A107770(n+1))` -/
def P3636713025618763122.Spec : Prop :=
  ∀ n, P3636713025618763122.a n = A078579 (n + 1)

end A078579

/-! ## A078579.P12155762843588428536

`A099985(A040040(n+1))`
-/

namespace A078579.P12155762843588428536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099985 (A040040 (n + 1)).toNat

end

end A078579.P12155762843588428536

namespace A078579

/-- `A099985(A040040(n+1))` -/
def P12155762843588428536.Spec : Prop :=
  ∀ n, P12155762843588428536.a n = A078579 (n + 1)

end A078579

/-! ## A078579.P415707314450147062

`A080398(A001359(n+1))`
-/

namespace A078579.P415707314450147062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080398 (A001359 (n + 1)).toNat

end

end A078579.P415707314450147062

namespace A078579

/-- `A080398(A001359(n+1))` -/
def P415707314450147062.Spec : Prop :=
  ∀ n, P415707314450147062.a n = A078579 (n + 1)

end A078579

/-! ## A078579.P8108816593140602404

`A080400(A006512(n+1))`
-/

namespace A078579.P8108816593140602404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080400 (A006512 (n + 1)).toNat

end

end A078579.P8108816593140602404

namespace A078579

/-- `A080400(A006512(n+1))` -/
def P8108816593140602404.Spec : Prop :=
  ∀ n, P8108816593140602404.a n = A078579 (n + 1)

end A078579

/-! ## A078579.P8663973885744812336

`A089384(A054735(n+1))`
-/

namespace A078579.P8663973885744812336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089384 (A054735 (n + 1)).toNat

end

end A078579.P8663973885744812336

namespace A078579

/-- `A089384(A054735(n+1))` -/
def P8663973885744812336.Spec : Prop :=
  ∀ n, P8663973885744812336.a n = A078579 (n + 1)

end A078579

/-! ## A078579.P7065078273998820104

`A281495(A082496(n+1))`
-/

namespace A078579.P7065078273998820104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281495 (A082496 (n + 1)).toNat

end

end A078579.P7065078273998820104

namespace A078579

/-- `A281495(A082496(n+1))` -/
def P7065078273998820104.Spec : Prop :=
  ∀ n, P7065078273998820104.a n = A078579 (n + 1)

end A078579

/-!
# A078580: Moebius function mu of the average of n-th twin prime pair.

The programs for A078580, the canonical program `A078580.P13382631111612144934` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078580 has offset 1).

The definition of A078580 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078580.P13382631111612144934

`A008683(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078580

/-- `A008683(A014574(n+1))` -/
def P13382631111612144934.Spec : Prop :=
  ∀ n, P13382631111612144934.a n = A078580 (n + 1)

theorem P13382631111612144934.correct : P13382631111612144934.Spec := by
  intro n
  simp only [A078580, Nat.add_sub_cancel]

end A078580

/-! ## A078580.P9179077819701322678

`∏{e}[A014574(n+1), -floor(1/#)]`
-/

namespace A078580.P9179077819701322678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-⌊1 / (Nat.factorization (f1 n).natAbs p : ℚ)⌋)

end

end A078580.P9179077819701322678

namespace A078580

/-- `∏{e}[A014574(n+1), -floor(1/#)]` -/
def P9179077819701322678.Spec : Prop :=
  ∀ n, P9179077819701322678.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P15552225034313180360

`round(2/∏{e}[4*A040040(n+1), -#²])`
-/

namespace A078580.P15552225034313180360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A040040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-(Nat.factorization (f1 n).natAbs p ^ 2 : ℤ)) : ℤ) : ℚ))

end

end A078580.P15552225034313180360

namespace A078580

/-- `round(2/∏{e}[4*A040040(n+1), -#²])` -/
def P15552225034313180360.Spec : Prop :=
  ∀ n, P15552225034313180360.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P4482343015308696171

`A079627(A029707(1+n))`
-/

namespace A078580.P4482343015308696171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079627 (A029707 (1 + n)).toNat

end

end A078580.P4482343015308696171

namespace A078580

/-- `A079627(A029707(1+n))` -/
def P4482343015308696171.Spec : Prop :=
  ∀ n, P4482343015308696171.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P5478182182494686165

`A089451(A107770(n+1))`
-/

namespace A078580.P5478182182494686165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089451 (A107770 (n + 1)).toNat

end

end A078580.P5478182182494686165

namespace A078580

/-- `A089451(A107770(n+1))` -/
def P5478182182494686165.Spec : Prop :=
  ∀ n, P5478182182494686165.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P721477883941558745

`A099991(A040040(n+1))`
-/

namespace A078580.P721477883941558745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099991 (A040040 (n + 1)).toNat

end

end A078580.P721477883941558745

namespace A078580

/-- `A099991(A040040(n+1))` -/
def P721477883941558745.Spec : Prop :=
  ∀ n, P721477883941558745.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P6558979349187900039

`A098018(A006512(n+1))`
-/

namespace A078580.P6558979349187900039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098018 (A006512 (n + 1)).toNat

end

end A078580.P6558979349187900039

namespace A078580

/-- `A098018(A006512(n+1))` -/
def P6558979349187900039.Spec : Prop :=
  ∀ n, P6558979349187900039.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P3542385252537645634

`A344863(A001359(n+1))`
-/

namespace A078580.P3542385252537645634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344863 (A001359 (n + 1)).toNat

end

end A078580.P3542385252537645634

namespace A078580

/-- `A344863(A001359(n+1))` -/
def P3542385252537645634.Spec : Prop :=
  ∀ n, P3542385252537645634.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P4571727263128828290

`A143519(A054735(n+1))`
-/

namespace A078580.P4571727263128828290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143519 (A054735 (n + 1)).toNat

end

end A078580.P4571727263128828290

namespace A078580

/-- `A143519(A054735(n+1))` -/
def P4571727263128828290.Spec : Prop :=
  ∀ n, P4571727263128828290.a n = A078580 (n + 1)

end A078580

/-! ## A078580.P2988785050075580268

`A343910(A176810(n+1))`
-/

namespace A078580.P2988785050075580268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343910 (A176810 (n + 1)).toNat

end

end A078580.P2988785050075580268

namespace A078580

/-- `A343910(A176810(n+1))` -/
def P2988785050075580268.Spec : Prop :=
  ∀ n, P2988785050075580268.a n = A078580 (n + 1)

end A078580

/-!
# A078581: Arithmetic derivative of the average of n-th twin prime pair.

The programs for A078581, the canonical program `A078581.P15978629172773451273` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078581 has offset 1).

The definition of A078581 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014574, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078581.P15978629172773451273

`A003415(A014574(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A078581

/-- `A003415(A014574(n+1))` -/
def P15978629172773451273.Spec : Prop :=
  ∀ n, P15978629172773451273.a n = A078581 (n + 1)

theorem P15978629172773451273.correct : P15978629172773451273.Spec := by
  intro n
  simp only [A078581, Nat.add_sub_cancel]

end A078581

/-! ## A078581.P3438132488133172011

`A068719(A040040(n+1))`
-/

namespace A078581.P3438132488133172011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068719 (A040040 (n + 1)).toNat

end

end A078581.P3438132488133172011

namespace A078581

/-- `A068719(A040040(n+1))` -/
def P3438132488133172011.Spec : Prop :=
  ∀ n, P3438132488133172011.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P8302280069672964555

`A351571(A001359(n+1))`
-/

namespace A078581.P8302280069672964555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351571 (A001359 (n + 1)).toNat

end

end A078581.P8302280069672964555

namespace A078581

/-- `A351571(A001359(n+1))` -/
def P8302280069672964555.Spec : Prop :=
  ∀ n, P8302280069672964555.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P7019246331930246194

`A328237(A001359(n+1))`
-/

namespace A078581.P7019246331930246194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328237 (A001359 (n + 1)).toNat

end

end A078581.P7019246331930246194

namespace A078581

/-- `A328237(A001359(n+1))` -/
def P7019246331930246194.Spec : Prop :=
  ∀ n, P7019246331930246194.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P12660479214271979059

`A344024(A124588(n+2))`
-/

namespace A078581.P12660479214271979059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344024 (A124588 (n + 2)).toNat

end

end A078581.P12660479214271979059

namespace A078581

/-- `A344024(A124588(n+2))` -/
def P12660479214271979059.Spec : Prop :=
  ∀ n, P12660479214271979059.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P4621954044169600261

`A342925(A144834(n+1)+1)`
-/

namespace A078581.P4621954044169600261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342925 (A144834 (n + 1) + 1).toNat

end

end A078581.P4621954044169600261

namespace A078581

/-- `A342925(A144834(n+1)+1)` -/
def P4621954044169600261.Spec : Prop :=
  ∀ n, P4621954044169600261.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P6139409554483324763

`A260624(A169643(n+1))`
-/

namespace A078581.P6139409554483324763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260624 (A169643 (n + 1)).toNat

end

end A078581.P6139409554483324763

namespace A078581

/-- `A260624(A169643(n+1))` -/
def P6139409554483324763.Spec : Prop :=
  ∀ n, P6139409554483324763.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P865404187598518963

`A099310(A006512(n+1))`
-/

namespace A078581.P865404187598518963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099310 (A006512 (n + 1)).toNat

end

end A078581.P865404187598518963

namespace A078581

/-- `A099310(A006512(n+1))` -/
def P865404187598518963.Spec : Prop :=
  ∀ n, P865404187598518963.a n = A078581 (n + 1)

end A078581

/-! ## A078581.P9047406287111687881

`A068512(A054735(n+1))`
-/

namespace A078581.P9047406287111687881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068512 (A054735 (n + 1)).toNat

end

end A078581.P9047406287111687881

namespace A078581

/-- `A068512(A054735(n+1))` -/
def P9047406287111687881.Spec : Prop :=
  ∀ n, P9047406287111687881.a n = A078581 (n + 1)

end A078581

/-!
# A078583: Numbers k such that 2^k - prime(k) is prime.

The programs for A078583, there is no canonical definition to state claims against.
-/

/-! ## A078583.P6161493220479548463

`A000720(A078686(n+1))`
-/

namespace A078583.P6161493220479548463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A078686 (n + 1)).toNat

end

end A078583.P6161493220479548463

/-! ## A078583.P13542724908761413423

`A061395(or(1, A078686(n+1)))`
-/

namespace A078583.P13542724908761413423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A078686 (n + 1))).toNat

end

end A078583.P13542724908761413423

/-! ## A078583.P8808560105522639149

`∑{d}[A078686(n+1), A061395(#)]`
-/

namespace A078583.P8808560105522639149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A078583.P8808560105522639149

/-! ## A078583.P4447459078854516861

`A061395(2*A078686(n+1))`
-/

namespace A078583.P4447459078854516861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A078686 (n + 1)).toNat

end

end A078583.P4447459078854516861

/-!
# A078584: a(n) = prime(2n) - prime(2n-1).

The programs for A078584, the canonical program `A078584.P9091488304949966444` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078584 has offset 1).

The definition of A078584 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(2*(n+1))-A000040(2*(n+1)-1)` (program `A078584.P9091488304949966444`, by `A078584.P9091488304949966444.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A078584.P9091488304949966444

`A000040(2*(n+1))-A000040(2*(n+1)-1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A078584

/-- `A000040(2*(n+1))-A000040(2*(n+1)-1)` -/
def P9091488304949966444.Spec : Prop :=
  ∀ n, P9091488304949966444.a n = A078584 (n + 1)

theorem P9091488304949966444.correct : P9091488304949966444.Spec := by
  intro n
  simp only [A078584, Nat.add_sub_cancel]

end A078584

/-! ## A078584.P12945203673308507248

`A001223(Δ[n²])`
-/

namespace A078584.P12945203673308507248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A078584.P12945203673308507248

namespace A078584

/-- `A001223(Δ[n²])` -/
def P12945203673308507248.Spec : Prop :=
  ∀ n, P12945203673308507248.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P18414486940805299967

`Δ[A008347(2*n)]`
-/

namespace A078584.P18414486940805299967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A078584.P18414486940805299967

namespace A078584

/-- `Δ[A008347(2*n)]` -/
def P18414486940805299967.Spec : Prop :=
  ∀ n, P18414486940805299967.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P12756842409921333455

`A256737(n+1)+1`
-/

namespace A078584.P12756842409921333455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256737 (n + 1) + 1

end

end A078584.P12756842409921333455

namespace A078584

/-- `A256737(n+1)+1` -/
def P12756842409921333455.Spec : Prop :=
  ∀ n, P12756842409921333455.a n = A078584 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12756842409921333455.correct : P12756842409921333455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078584] [A078584.P12756842409921333455.a, A078584.P9091488304949966444.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A256737, A256737.P13208491588822294872.a]

end A078584

/-! ## A078584.P11581156085993235477

`A110854(n)+a(n-1)` with `a(0)=1`
-/

namespace A078584.P11581156085993235477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110854 n + a (n - 1)

end

end A078584.P11581156085993235477

namespace A078584

/-- `A110854(n)+a(n-1)` -/
def P11581156085993235477.Spec : Prop :=
  ∀ n, P11581156085993235477.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P11186289337211263207

`A015906(A256737(n+1))`
-/

namespace A078584.P11186289337211263207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015906 (A256737 (n + 1)).toNat

end

end A078584.P11186289337211263207

namespace A078584

/-- `A015906(A256737(n+1))` -/
def P11186289337211263207.Spec : Prop :=
  ∀ n, P11186289337211263207.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P7530804761030112779

`A031215(n+1)-A031368(n+1)`
-/

namespace A078584.P7530804761030112779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1) - A031368 (n + 1)

end

end A078584.P7530804761030112779

namespace A078584

/-- `A031215(n+1)-A031368(n+1)` -/
def P7530804761030112779.Spec : Prop :=
  ∀ n, P7530804761030112779.a n = A078584 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7530804761030112779.correct : P7530804761030112779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078584] [A078584.P7530804761030112779.a, A078584.P9091488304949966444.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a, A031368, A031368.P13740709942306963407.a]

end A078584

/-! ## A078584.P2383194618576056144

`A155067(n+1)-A088680(n+1)`
-/

namespace A078584.P2383194618576056144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155067 (n + 1) - A088680 (n + 1)

end

end A078584.P2383194618576056144

namespace A078584

/-- `A155067(n+1)-A088680(n+1)` -/
def P2383194618576056144.Spec : Prop :=
  ∀ n, P2383194618576056144.a n = A078584 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2383194618576056144.correct : P2383194618576056144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A078584] [A078584.P2383194618576056144.a, A078584.P9091488304949966444.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A088680, A088680.P2200563258996376312.a, A155067, A155067.P7765073929489632747.a, A031131, A031131.P2453725465626413076.a]

end A078584

/-! ## A078584.P16642102582761234788

`A092163(n+1)-A345071(n+1)`
-/

namespace A078584.P16642102582761234788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092163 (n + 1) - A345071 (n + 1)

end

end A078584.P16642102582761234788

namespace A078584

/-- `A092163(n+1)-A345071(n+1)` -/
def P16642102582761234788.Spec : Prop :=
  ∀ n, P16642102582761234788.a n = A078584 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16642102582761234788.correct : P16642102582761234788.Spec := by
  intro n
  simp only [A078584, Nat.add_sub_cancel, A078584.P16642102582761234788.a, A078584.P9091488304949966444.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A092163, A092163.P2119975698864424644.a, A345071, A345071.P17369145219068528899.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A078584

/-! ## A078584.P16947746663400964062

`A077133(n+1)-A008347(2*n)`
-/

namespace A078584.P16947746663400964062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077133 (n + 1) - A008347 (2 * n)

end

end A078584.P16947746663400964062

namespace A078584

/-- `A077133(n+1)-A008347(2*n)` -/
def P16947746663400964062.Spec : Prop :=
  ∀ n, P16947746663400964062.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P9789158427970461576

`A007795(n+1)%A031368(n+1)`
-/

namespace A078584.P9789158427970461576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007795 (n + 1)) (A031368 (n + 1))

end

end A078584.P9789158427970461576

namespace A078584

/-- `A007795(n+1)%A031368(n+1)` -/
def P9789158427970461576.Spec : Prop :=
  ∀ n, P9789158427970461576.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P13836254030914177363

`A100479(n+1)%A031368(n+1)`
-/

namespace A078584.P13836254030914177363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100479 (n + 1)) (A031368 (n + 1))

end

end A078584.P13836254030914177363

namespace A078584

/-- `A100479(n+1)%A031368(n+1)` -/
def P13836254030914177363.Spec : Prop :=
  ∀ n, P13836254030914177363.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P7242601928508387199

`A008866(Δ[n²])`
-/

namespace A078584.P7242601928508387199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008866 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A078584.P7242601928508387199

namespace A078584

/-- `A008866(Δ[n²])` -/
def P7242601928508387199.Spec : Prop :=
  ∀ n, P7242601928508387199.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P5341267292688195843

`A075526(Δ[n²])`
-/

namespace A078584.P5341267292688195843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A078584.P5341267292688195843

namespace A078584

/-- `A075526(Δ[n²])` -/
def P5341267292688195843.Spec : Prop :=
  ∀ n, P5341267292688195843.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P4792143031147340925

`Δ[A083236(2*n)]`
-/

namespace A078584.P4792143031147340925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083236 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A078584.P4792143031147340925

namespace A078584

/-- `Δ[A083236(2*n)]` -/
def P4792143031147340925.Spec : Prop :=
  ∀ n, P4792143031147340925.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P13245233428960276291

`sqrt(A076821(Δ[n²]))`
-/

namespace A078584.P13245233428960276291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A076821 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A078584.P13245233428960276291

namespace A078584

/-- `sqrt(A076821(Δ[n²]))` -/
def P13245233428960276291.Spec : Prop :=
  ∀ n, P13245233428960276291.a n = (A078584 (n + 1) : ℝ)

end A078584

/-! ## A078584.P18254155534974903103

`log2(A218075(Δ[n²]))`
-/

namespace A078584.P18254155534974903103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A218075 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A078584.P18254155534974903103

namespace A078584

/-- `log2(A218075(Δ[n²]))` -/
def P18254155534974903103.Spec : Prop :=
  ∀ n, P18254155534974903103.a n = (A078584 (n + 1) : ℝ)

end A078584

/-! ## A078584.P4540667713155277152

`A054541(2*(n+1))`
-/

namespace A078584.P4540667713155277152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (2 * (n + 1))

end

end A078584.P4540667713155277152

namespace A078584

/-- `A054541(2*(n+1))` -/
def P4540667713155277152.Spec : Prop :=
  ∀ n, P4540667713155277152.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P7601817148938780140

`A125266(2*(n+1))`
-/

namespace A078584.P7601817148938780140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (2 * (n + 1))

end

end A078584.P7601817148938780140

namespace A078584

/-- `A125266(2*(n+1))` -/
def P7601817148938780140.Spec : Prop :=
  ∀ n, P7601817148938780140.a n = A078584 (n + 1)

end A078584

/-! ## A078584.P7593559758544810720

`val(A140299(2*n), 4)`
-/

namespace A078584.P7593559758544810720
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A140299 (2 * n)).toNat 4

end

end A078584.P7593559758544810720

namespace A078584

/-- `val(A140299(2*n), 4)` -/
def P7593559758544810720.Spec : Prop :=
  ∀ n, (P7593559758544810720.a n : ℤ) = A078584 (n + 1)

end A078584

/-!
# A078586: a(n) is the product of the first n primes of the form 4k+3.

The programs for A078586, there is no canonical definition to state claims against.
-/

/-! ## A078586.P4820036037453815859

`∏[p?[record[xor(3, n)]]]`
-/

namespace A078586.P4820036037453815859
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A078586.P4820036037453815859

/-! ## A078586.P15612762787696930309

`∏[p?[4*n-1]]`
-/

namespace A078586.P15612762787696930309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A078586.P15612762787696930309

/-! ## A078586.P3374814377752988364

`∏[record[∑{p}[4*(n-2)+11, #]]]`
-/

namespace A078586.P3374814377752988364
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) - 2) + 11

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A078586.P3374814377752988364

/-! ## A078586.P9936796090638646697

`a(n-1)*p?[a(n-1)+4]` with `a(0)=3`
-/

namespace A078586.P9936796090638646697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A078586.P9936796090638646697

/-!
# A078587: Largest prime p such that p<n and 2n-p is also prime.

The programs for A078587, there is no canonical definition to state claims against.
-/

/-! ## A078587.P9679248608298160509

`2*(n+4)-A078496(n+4)`
-/

namespace A078587.P9679248608298160509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 4) : ℤ) - A078496 (n + 4)

end

end A078587.P9679248608298160509

/-! ## A078587.P10687758470109585539

`4-A082467(n+4)+n`
-/

namespace A078587.P10687758470109585539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A082467 (n + 4) + (n : ℤ)

end

end A078587.P10687758470109585539

/-! ## A078587.P9644440646185363762

`4-sqrt(A143697(4+n))+n`
-/

namespace A078587.P9644440646185363762
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 - Real.sqrt (A143697 (4 + n) : ℝ) + (n : ℝ)

end

end A078587.P9644440646185363762

/-! ## A078587.P9278887754928551403

`A020705(n)-A082467(n+4)`
-/

namespace A078587.P9278887754928551403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 n - A082467 (n + 4)

end

end A078587.P9278887754928551403

/-! ## A078587.P9543984022274629977

`A020744(n)%A078496(n+4)`
-/

namespace A078587.P9543984022274629977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020744 n) (A078496 (n + 4))

end

end A078587.P9543984022274629977

/-! ## A078587.P4574171073515982089

`A020705(n)-sqrt(A143697(n+4))`
-/

namespace A078587.P4574171073515982089
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A020705 n : ℝ) - Real.sqrt (A143697 (n + 4) : ℝ)

end

end A078587.P4574171073515982089

/-! ## A078587.P11490446369187851047

`A020744(n+2)-A020705(A078496(n+4))`
-/

namespace A078587.P11490446369187851047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020744 (n + 2) - A020705 (A078496 (n + 4)).toNat

end

end A078587.P11490446369187851047

/-! ## A078587.P2127607936914351827

`A241686(4+n)`
-/

namespace A078587.P2127607936914351827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241686 (4 + n)

end

end A078587.P2127607936914351827

/-! ## A078587.P3818561697452451467

`4-A138567(n+4)+n`
-/

namespace A078587.P3818561697452451467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A138567 (n + 4) + (n : ℤ)

end

end A078587.P3818561697452451467

/-!
# A078588: a(n) = 1 if the integer multiple of phi nearest n is greater than n, otherwise 0, where phi = (1+sqrt(5))/2.

The programs for A078588, the canonical program `A078588.P12729353000492278480` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078588 has offset 0).

The definition of A078588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A078588.P15072463812485287043

`(n+floor(n*sqrt(5)))%2`
-/

namespace A078588.P15072463812485287043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) + ⌊(n : ℝ) * Real.sqrt (5 : ℝ)⌋) 2

end

end A078588.P15072463812485287043

namespace A078588

/-- `(n+floor(n*sqrt(5)))%2` -/
def P15072463812485287043.Spec : Prop :=
  ∀ n, P15072463812485287043.a n = A078588 n

end A078588

/-! ## A078588.P12729353000492278480

`round(ϕ*n)-floor(ϕ*n)`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078588

/-- `round(ϕ*n)-floor(ϕ*n)` -/
def P12729353000492278480.Spec : Prop :=
  ∀ n, P12729353000492278480.a n = A078588 n

theorem P12729353000492278480.correct : P12729353000492278480.Spec := by
  intro n
  simp only [A078588]

end A078588

/-! ## A078588.P1163488987102394382

`and(1, floor(2*ϕ*n))`
-/

namespace A078588.P1163488987102394382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

end

end A078588.P1163488987102394382

namespace A078588

/-- `and(1, floor(2*ϕ*n))` -/
def P1163488987102394382.Spec : Prop :=
  ∀ n, P1163488987102394382.a n = A078588 n

end A078588

/-! ## A078588.P1384862292877381033

`(floor(2*ϕ*n)%2)²`
-/

namespace A078588.P1384862292877381033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * (Real.goldenRatio * (n : ℝ))⌋ 2 ^ 2

end

end A078588.P1384862292877381033

namespace A078588

/-- `(floor(2*ϕ*n)%2)²` -/
def P1384862292877381033.Spec : Prop :=
  ∀ n, P1384862292877381033.a n = A078588 n

end A078588

/-! ## A078588.P13707372779191490450

`sqrt(floor(2*n/ϕ)%2)`
-/

namespace A078588.P13707372779191490450
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.tmod ⌊(2 * n : ℝ) / Real.goldenRatio⌋ 2 : ℝ)

end

end A078588.P13707372779191490450

namespace A078588

/-- `sqrt(floor(2*n/ϕ)%2)` -/
def P13707372779191490450.Spec : Prop :=
  ∀ n, P13707372779191490450.a n = (A078588 n : ℝ)

end A078588

/-! ## A078588.P1158115123808832495

`(floor(2/ϕ*n)%2)^6`
-/

namespace A078588.P1158115123808832495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 / Real.goldenRatio * (n : ℝ)⌋ 2 ^ 6

end

end A078588.P1158115123808832495

namespace A078588

/-- `(floor(2/ϕ*n)%2)^6` -/
def P1158115123808832495.Spec : Prop :=
  ∀ n, P1158115123808832495.a n = A078588 n

end A078588

/-! ## A078588.P16693071137207200463

`and(1, floor(n*(1+sqrt(5))))²`
-/

namespace A078588.P16693071137207200463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌊(n : ℝ) * (1 + Real.sqrt (5 : ℝ))⌋ ^ 2

end

end A078588.P16693071137207200463

namespace A078588

/-- `and(1, floor(n*(1+sqrt(5))))²` -/
def P16693071137207200463.Spec : Prop :=
  ∀ n, P16693071137207200463.a n = A078588 n

end A078588

/-! ## A078588.P4406402300490491278

`C(round(n*ϕ²), comp[ceil(ϕ*n)])`
-/

namespace A078588.P4406402300490491278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (n : ℝ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((n : ℝ) * Real.goldenRatio ^ 2)).toNat (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A078588.P4406402300490491278

namespace A078588

/-- `C(round(n*ϕ²), comp[ceil(ϕ*n)])` -/
def P4406402300490491278.Spec : Prop :=
  ∀ n, (P4406402300490491278.a n : ℤ) = A078588 n

end A078588

/-! ## A078588.P10728224800885101664

`char[A005652(n+1)]`
-/

namespace A078588.P10728224800885101664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005652 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A078588.P10728224800885101664

namespace A078588

/-- `char[A005652(n+1)]` -/
def P10728224800885101664.Spec : Prop :=
  ∀ n, (P10728224800885101664.a n : ℤ) = A078588 n

end A078588

/-! ## A078588.P5882685041351094287

`Δ[fp[A279934(n+1)]]`
-/

namespace A078588.P5882685041351094287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279934 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A078588.P5882685041351094287

namespace A078588

/-- `Δ[fp[A279934(n+1)]]` -/
def P5882685041351094287.Spec : Prop :=
  ∀ n, P5882685041351094287.a n = A078588 n

end A078588

/-! ## A078588.P6674283029793176364

`a(1-A089809(n))` with `a(0)=0, a(1)=1`
-/

namespace A078588.P6674283029793176364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (1 - A089809 n).toNat

end

end A078588.P6674283029793176364

namespace A078588

/-- `a(1-A089809(n))` -/
def P6674283029793176364.Spec : Prop :=
  ∀ n, (P6674283029793176364.a n : ℤ) = A078588 n

end A078588

/-! ## A078588.P118828882961947153

`a(A188189(n)+a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A078588.P118828882961947153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (A188189 n + (a (n - 2) : ℤ)).toNat

end

end A078588.P118828882961947153

namespace A078588

/-- `a(A188189(n)+a(n-2))` -/
def P118828882961947153.Spec : Prop :=
  ∀ n, (P118828882961947153.a n : ℤ) = A078588 n

end A078588

/-! ## A078588.P15459350570849567127

`A000035(A195172(n))`
-/

namespace A078588.P15459350570849567127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A195172 n).toNat

end

end A078588.P15459350570849567127

namespace A078588

/-- `A000035(A195172(n))` -/
def P15459350570849567127.Spec : Prop :=
  ∀ n, P15459350570849567127.a n = A078588 n

end A078588

/-! ## A078588.P9264887330165733869

`A096270(A004937(n))`
-/

namespace A078588.P9264887330165733869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 (A004937 n).toNat

end

end A078588.P9264887330165733869

namespace A078588

/-- `A096270(A004937(n))` -/
def P9264887330165733869.Spec : Prop :=
  ∀ n, P9264887330165733869.a n = A078588 n

end A078588

/-! ## A078588.P7163880136264785872

`A166946(A026351(n))`
-/

namespace A078588.P7163880136264785872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166946 (A026351 n).toNat

end

end A078588.P7163880136264785872

namespace A078588

/-- `A166946(A026351(n))` -/
def P7163880136264785872.Spec : Prop :=
  ∀ n, P7163880136264785872.a n = A078588 n

end A078588

/-! ## A078588.P16513429560923995688

`A327174(A004919(n))`
-/

namespace A078588.P16513429560923995688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327174 (A004919 n).toNat

end

end A078588.P16513429560923995688

namespace A078588

/-- `A327174(A004919(n))` -/
def P16513429560923995688.Spec : Prop :=
  ∀ n, P16513429560923995688.a n = A078588 n

end A078588

/-! ## A078588.P14084879572599048220

`A171587(A004273(n))`
-/

namespace A078588.P14084879572599048220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171587 (A004273 n).toNat

end

end A078588.P14084879572599048220

namespace A078588

/-- `A171587(A004273(n))` -/
def P14084879572599048220.Spec : Prop :=
  ∀ n, P14084879572599048220.a n = A078588 n

end A078588

/-! ## A078588.P13966022514513693079

`A003849(A004976(n))`
-/

namespace A078588.P13966022514513693079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A004976 n).toNat

end

end A078588.P13966022514513693079

namespace A078588

/-- `A003849(A004976(n))` -/
def P13966022514513693079.Spec : Prop :=
  ∀ n, P13966022514513693079.a n = A078588 n

end A078588

/-! ## A078588.P11983185467198905222

`A005614(A004976(n)+1)`
-/

namespace A078588.P11983185467198905222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 (A004976 n + 1).toNat

end

end A078588.P11983185467198905222

namespace A078588

/-- `A005614(A004976(n)+1)` -/
def P11983185467198905222.Spec : Prop :=
  ∀ n, P11983185467198905222.a n = A078588 n

end A078588

/-! ## A078588.P1565969747823983840

`A267860(A026352(2*n)+1)`
-/

namespace A078588.P1565969747823983840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267860 (A026352 (2 * n) + 1).toNat

end

end A078588.P1565969747823983840

namespace A078588

/-- `A267860(A026352(2*n)+1)` -/
def P1565969747823983840.Spec : Prop :=
  ∀ n, P1565969747823983840.a n = A078588 n

end A078588

/-!
# A078589: a(1)=0, a(2)=1, a(n) = abs(abs(a(n-1)) - a(n-2) - n + 1).

The programs for A078589, the canonical program `A078589.P8228596327923209022` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078589 has offset 1).

The definition of A078589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `abs(abs(a(n-1))-a(n-2)-n)` (program `A078589.P8228596327923209022`, by `A078589.P8228596327923209022.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A078589.P8228596327923209022

`abs(abs(a(n-1))-a(n-2)-n)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A078589

/-- `abs(abs(a(n-1))-a(n-2)-n)` -/
def P8228596327923209022.Spec : Prop :=
  ∀ n, P8228596327923209022.a n = A078589 (n + 1)

theorem P8228596327923209022.correct : P8228596327923209022.Spec := by
  intro n
  simp only [A078589, Nat.add_sub_cancel]

end A078589

/-! ## A078589.P14358001684254719470

`abs(1+abs(a(n-1))-a(n-2)-(n+1))` with `a(0)=0, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A078589.P14358001684254719470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  |(1 + (|a (n - 1)| - a (n - 2) - (n + 1 : ℤ)))|

end

end A078589.P14358001684254719470

namespace A078589

/-- `abs(1+abs(a(n-1))-a(n-2)-(n+1))` -/
def P14358001684254719470.Spec : Prop :=
  ∀ n, P14358001684254719470.a n = A078589 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14358001684254719470.correct : P14358001684254719470.Spec := by
  intro n
  simp only [A078589, Nat.add_sub_cancel, A078589.P14358001684254719470.a, A078589.P8228596327923209022.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A078589

/-! ## A078589.P10607048922423825714

`abs(abs(a(n-1))-a(n-2)-(n+1)+1)` with `a(0)=0, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A078589.P10607048922423825714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  |(|a (n - 1)| - a (n - 2) - (n + 1 : ℤ) + 1)|

end

end A078589.P10607048922423825714

namespace A078589

/-- `abs(abs(a(n-1))-a(n-2)-(n+1)+1)` -/
def P10607048922423825714.Spec : Prop :=
  ∀ n, P10607048922423825714.a n = A078589 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10607048922423825714.correct : P10607048922423825714.Spec := by
  intro n
  simp only [A078589, Nat.add_sub_cancel, A078589.P10607048922423825714.a, A078589.P8228596327923209022.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A078589

/-! ## A078589.P11558708899264370084

`abs(a(n-1)-(a(n-2)+n))` with `a(0)=0, a(1)=1`
-/

namespace A078589.P11558708899264370084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  |a (n - 1) - (a (n - 2) + (n : ℤ))|

end

end A078589.P11558708899264370084

namespace A078589

/-- `abs(a(n-1)-(a(n-2)+n))` -/
def P11558708899264370084.Spec : Prop :=
  ∀ n, P11558708899264370084.a n = A078589 (n + 1)

end A078589

/-! ## A078589.P14738070287699315590

`abs(a(n-1)-a(n-2)-n)` with `a(0)=0, a(1)=1`
-/

namespace A078589.P14738070287699315590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  |a (n - 1) - a (n - 2) - (n : ℤ)|

end

end A078589.P14738070287699315590

namespace A078589

/-- `abs(a(n-1)-a(n-2)-n)` -/
def P14738070287699315590.Spec : Prop :=
  ∀ n, P14738070287699315590.a n = A078589 (n + 1)

end A078589

/-! ## A078589.P15631652290569916643

`(a(n-1)-(a(n-2)+n))²^(1/2)` with `a(0)=0, a(1)=1`
-/

namespace A078589.P15631652290569916643
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((a (n - 1) - (a (n - 2) + (n : ℝ))) ^ 2) ^ ((1 : ℚ) / 2 : ℝ)

end

end A078589.P15631652290569916643

namespace A078589

/-- `(a(n-1)-(a(n-2)+n))²^(1/2)` -/
def P15631652290569916643.Spec : Prop :=
  ∀ n, P15631652290569916643.a n = (A078589 (n + 1) : ℝ)

end A078589

/-! ## A078589.P7265793199813363844

`(a(n-1)-a(n-2)-n)²^(1/2)` with `a(0)=0, a(1)=1`
-/

namespace A078589.P7265793199813363844
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((a (n - 1) - a (n - 2) - (n : ℝ)) ^ 2) ^ ((1 : ℚ) / 2 : ℝ)

end

end A078589.P7265793199813363844

namespace A078589

/-- `(a(n-1)-a(n-2)-n)²^(1/2)` -/
def P7265793199813363844.Spec : Prop :=
  ∀ n, P7265793199813363844.a n = (A078589 (n + 1) : ℝ)

end A078589

/-! ## A078589.P8415485197805998426

`gcd(a(n-1)-(a(n-2)+n), n%-1)` with `a(0)=0, a(1)=1`
-/

namespace A078589.P8415485197805998426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.gcd ((a (n - 1) : ℤ) - (a (n - 2) + n : ℤ)) (Int.tmod (n : ℤ) (-1))

end

end A078589.P8415485197805998426

namespace A078589

/-- `gcd(a(n-1)-(a(n-2)+n), n%-1)` -/
def P8415485197805998426.Spec : Prop :=
  ∀ n, (P8415485197805998426.a n : ℤ) = A078589 (n + 1)

end A078589

/-! ## A078589.P17170064434987808301

`lcm(2, 2*(a(n-1)-(a(n-2)+n)))/2` with `a(0)=0, a(1)=1`
-/

namespace A078589.P17170064434987808301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Int.lcm 2 (SequenceMachineLib.roundAway (2 * (a (n - 1) - (a (n - 2) + (n : ℚ))))) : ℚ) / 2

end

end A078589.P17170064434987808301

namespace A078589

/-- `lcm(2, 2*(a(n-1)-(a(n-2)+n)))/2` -/
def P17170064434987808301.Spec : Prop :=
  ∀ n, P17170064434987808301.a n = (A078589 (n + 1) : ℚ)

end A078589

/-! ## A078589.P2780782320751255020

`lcm(a(n-1)-(a(n-2)+n), a(n-2)+n-a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A078589.P2780782320751255020
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.lcm ((a (n - 1) : ℤ) - (a (n - 2) + n : ℤ)) ((a (n - 2) + n : ℤ) - (a (n - 1) : ℤ))

end

end A078589.P2780782320751255020

namespace A078589

/-- `lcm(a(n-1)-(a(n-2)+n), a(n-2)+n-a(n-1))` -/
def P2780782320751255020.Spec : Prop :=
  ∀ n, (P2780782320751255020.a n : ℤ) = A078589 (n + 1)

end A078589

/-!
# A078590: a(1)=1, a(2)=1, a(n)=(2^a(n-1) + 1)/a(n-2).

The programs for A078590, there is no canonical definition to state claims against.
-/

/-! ## A078590.P2551638786350929686

`(2^a(n-1)+1)/a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A078590.P2551638786350929686
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((2 : ℝ) ^ (a (n - 1)) + 1) / a (n - 2)

end

end A078590.P2551638786350929686

/-!
# A078591: Number of nonisomorphic ways a loop can cross a road (running East-West) 2n times.

The programs for A078591, there is no canonical definition to state claims against.
-/

/-! ## A078591.P8542183597442949596

`ceil(A005315(n)/2)`
-/

namespace A078591.P8542183597442949596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005315 n : ℚ) / 2⌉

end

end A078591.P8542183597442949596

/-! ## A078591.P6032760834361320742

`lcm(2, A005316(comp[T(n-1,k)+T(n-1,k-1)]))/2` with `a(0)=2`
-/

namespace A078591.P6032760834361320742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A005316 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)) : ℚ) / 2

end

end A078591.P6032760834361320742

/-! ## A078591.P5571662619501453064

`ceil(A005316(A004273(n))/2)`
-/

namespace A078591.P5571662619501453064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005316 (A004273 n).toNat : ℚ) / 2⌉

end

end A078591.P5571662619501453064

/-! ## A078591.P14665691136343482739

`round(A005315(n)/A040000(n))`
-/

namespace A078591.P14665691136343482739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A005315 n : ℚ) / (A040000 n : ℚ))

end

end A078591.P14665691136343482739

/-! ## A078591.P15221157094928066548

`A005315(A233583(n+1))/2`
-/

namespace A078591.P15221157094928066548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005315 (A233583 (n + 1)).toNat : ℚ) / 2

end

end A078591.P15221157094928066548

/-!
# A078592: Call two meanders from A005316 with 2n crossings equivalent if they differ by reflections in the X or Y axes. Sequence gives number of inequivalent meanders.

The programs for A078592, there is no canonical definition to state claims against.
-/

/-! ## A078592.P8626608194855517175

`(A005316(2*n)+A005316(n))/2`
-/

namespace A078592.P8626608194855517175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005316 (2 * n) + A005316 n : ℚ) / 2

end

end A078592.P8626608194855517175

/-! ## A078592.P9231612294553727231

`(A077054(n)+A005316(n))/2`
-/

namespace A078592.P9231612294553727231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077054 n + A005316 n : ℚ) / 2

end

end A078592.P9231612294553727231

/-! ## A078592.P1815645403397046381

`A077055(abs(1-2*n))`
-/

namespace A078592.P1815645403397046381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077055 |1 - (2 * n : ℤ)|.toNat

end

end A078592.P1815645403397046381

/-!
# A078593: Number of pairs (x,y) 1<=x<=y<=n such that 1/x+1/y+1/n < 1/2.

The programs for A078593, there is no canonical definition to state claims against.
-/

/-! ## A078593.P1298570096403995014

`∑[∑{e}[A051695(A233583(n+1)), #]]`
-/

namespace A078593.P1298570096403995014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051695 (A233583 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078593.P1298570096403995014

/-! ## A078593.P3133879250493235536

`A274947(∑[∑[floor((n²-n)/11)]])`
-/

namespace A078593.P3133879250493235536
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 11⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274947 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A078593.P3133879250493235536

/-! ## A078593.P6183649592316726005

`∑[A004233(A000383(n)²)]`
-/

namespace A078593.P6183649592316726005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004233 (A000383 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078593.P6183649592316726005

/-! ## A078593.P3495387097228289771

`∑[∑[A262695(A002529(n))]]`
-/

namespace A078593.P3495387097228289771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262695 (A002529 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A078593.P3495387097228289771

/-!
# A078594: Number of pairs (x,y) 1<=x<=y<=n such that 1/x+1/y+1/n > 1/2.

The programs for A078594, there is no canonical definition to state claims against.
-/

/-! ## A078594.P16896507792777147936

`A303431(lt[A202006(n+1), A178878(2*n+1)])`
-/

namespace A078594.P16896507792777147936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202006 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178878 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303431 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A078594.P16896507792777147936

/-!
# A078595: Number of pairs (x,y) 1<=x<=y<=n such that 1/x+1/y+1/n = 1/2.

The programs for A078595, there is no canonical definition to state claims against.
-/

/-! ## A078595.P3730530228691221934

`∑[n+1]-(A078594(n+1)+A078593(n+1))`
-/

namespace A078595.P3730530228691221934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A078594 (n + 1) + A078593 (n + 1))

end

end A078595.P3730530228691221934

/-!
# A078596: Numbers m such that there is at least one pair (x,y) 1 <= x <= y <= m such that 1/x + 1/y + 1/m = 1/phi(m).

The programs for A078596, there is no canonical definition to state claims against.
-/

/-! ## A078596.P16606311787933212795

`∩[A110654(A246692(n+2)), A290965(n+1)]`
-/

namespace A078596.P16606311787933212795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A246692 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078596.P16606311787933212795

/-! ## A078596.P11397087239514690295

`A324873(A147572(n+1))`
-/

namespace A078596.P11397087239514690295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324873 (A147572 (n + 1)).toNat

end

end A078596.P11397087239514690295

/-!
# A078597: Primes of the form p*(p+4)+2 where p and p+4 are primes.

The programs for A078597, there is no canonical definition to state claims against.
-/

/-! ## A078597.P16460614330130569598

`∩[A028870(n+1), A087679(n+1)]²-2`
-/

namespace A078597.P16460614330130569598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2 : ℤ) - 2

end

end A078597.P16460614330130569598

/-! ## A078597.P144138893076118582

`∩[A028871(n+1), A073577(A088762(n+1))]`
-/

namespace A078597.P144138893076118582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073577 (A088762 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A078597.P144138893076118582

/-! ## A078597.P1584710214900245492

`record[A059772(A087679(n+1))]`
-/

namespace A078597.P1584710214900245492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059772 (A087679 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A078597.P1584710214900245492

/-! ## A078597.P5812314922989868174

`A008865(∩[A028870(n+1), A087679(n+1)])`
-/

namespace A078597.P5812314922989868174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A078597.P5812314922989868174

/-! ## A078597.P3346635200734590913

`A164314(∩[A028870(n+1), A087679(n+1)])`
-/

namespace A078597.P3346635200734590913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164314 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A078597.P3346635200734590913

/-!
# A078598: Primes p for which one of the two factors in the factorization of the polynomial Sum_{i=0..p-1} p^i*x^(2i) has only positive coefficients.

The programs for A078598, there is no canonical definition to state claims against.
-/

/-! ## A078598.P10830669014617088044

`p?[A008574(n)-A337328(n+1)]`
-/

namespace A078598.P10830669014617088044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n - A337328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078598.P10830669014617088044

/-! ## A078598.P13794226000188020103

`p?[xor(A130824(n), A337328(n+1))]`
-/

namespace A078598.P13794226000188020103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A130824 n) (A337328 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078598.P13794226000188020103

/-! ## A078598.P8475575487928280115

`p?[C(A019425(2*n+1), A001221(n+1))-3]`
-/

namespace A078598.P8475575487928280115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A019425 (2 * n + 1)).toNat (A001221 (n + 1)).toNat : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078598.P8475575487928280115

/-! ## A078598.P5824619782220795711

`A007521(lt[A045931(n), lcm(6, n+1)/6])`
-/

namespace A078598.P5824619782220795711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045931 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 6 (n + 1) : ℚ) / 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007521 (SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n)

end

end A078598.P5824619782220795711

/-!
# A078599: Product of squarefree divisors of n.

The programs for A078599, the canonical program `A078599.P6674880348428160` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A078599 has offset 1).

The definition of A078599 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007875, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A078599.P6674880348428160

`A007947(n+1)^A007875(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A078599

/-- `A007947(n+1)^A007875(n+1)` -/
def P6674880348428160.Spec : Prop :=
  ∀ n, P6674880348428160.a n = (A078599 (n + 1) : ℚ)

end A078599

/-! ## A078599.P9562332429127797584

`A007955(A007947(n+1))`
-/

namespace A078599.P9562332429127797584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007955 (A007947 (n + 1)).toNat

end

end A078599.P9562332429127797584

namespace A078599

/-- `A007955(A007947(n+1))` -/
def P9562332429127797584.Spec : Prop :=
  ∀ n, P9562332429127797584.a n = A078599 (n + 1)

end A078599

/-! ## A078599.P17382909573168859231

`∏{d}[∏{p}[1+n, #], #]`
-/

namespace A078599.P17382909573168859231
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), d

end

end A078599.P17382909573168859231

namespace A078599

/-- `∏{d}[∏{p}[1+n, #], #]` -/
def P17382909573168859231.Spec : Prop :=
  ∀ n, (P17382909573168859231.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P15010612255785008118

`∏{d}[exp(∑{p}[n+1, log(#)]), #]`
-/

namespace A078599.P15010612255785008118
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (∑ p ∈ Nat.primeFactors (f2 n), Real.log (p : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A078599.P15010612255785008118

namespace A078599

/-- `∏{d}[exp(∑{p}[n+1, log(#)]), #]` -/
def P15010612255785008118.Spec : Prop :=
  ∀ n, (P15010612255785008118.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P9405239940629119003

`exp(∑{d}[∏{p}[n+1, #], log(#)])`
-/

namespace A078599.P9405239940629119003
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (∑ d ∈ Nat.divisors (f1 n), Real.log (d : ℝ))

end

end A078599.P9405239940629119003

namespace A078599

/-- `exp(∑{d}[∏{p}[n+1, #], log(#)])` -/
def P9405239940629119003.Spec : Prop :=
  ∀ n, P9405239940629119003.a n = (A078599 (n + 1) : ℝ)

end A078599

/-! ## A078599.P1047731018243344090

`∏{d}[2^∑{p}[n+1, log2(#)], #]`
-/

namespace A078599.P1047731018243344090
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (∑ p ∈ Nat.primeFactors (f2 n), Real.logb 2 (p : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A078599.P1047731018243344090

namespace A078599

/-- `∏{d}[2^∑{p}[n+1, log2(#)], #]` -/
def P1047731018243344090.Spec : Prop :=
  ∀ n, (P1047731018243344090.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P5417140750310142421

`∏{d}[abs(∏{p}[2*n-(n-1), -#]), #]`
-/

namespace A078599.P5417140750310142421
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ p ∈ Nat.primeFactors (f2 n).natAbs, (-(p : ℤ))|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078599.P5417140750310142421

namespace A078599

/-- `∏{d}[abs(∏{p}[2*n-(n-1), -#]), #]` -/
def P5417140750310142421.Spec : Prop :=
  ∀ n, (P5417140750310142421.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P16369244148752324447

`∏{d}[A007947(n+1), #]`
-/

namespace A078599.P16369244148752324447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078599.P16369244148752324447

namespace A078599

/-- `∏{d}[A007947(n+1), #]` -/
def P16369244148752324447.Spec : Prop :=
  ∀ n, (P16369244148752324447.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P18397032811532848604

`∏{d}[A062953(n+1), #]`
-/

namespace A078599.P18397032811532848604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062953 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078599.P18397032811532848604

namespace A078599

/-- `∏{d}[A062953(n+1), #]` -/
def P18397032811532848604.Spec : Prop :=
  ∀ n, (P18397032811532848604.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P13332464352668839735

`∏{d}[n+1, A385212(#)]`
-/

namespace A078599.P13332464352668839735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A385212 d

end

end A078599.P13332464352668839735

namespace A078599

/-- `∏{d}[n+1, A385212(#)]` -/
def P13332464352668839735.Spec : Prop :=
  ∀ n, P13332464352668839735.a n = A078599 (n + 1)

end A078599

/-! ## A078599.P7623078129767933227

`A061537(∏{p}[n+1, #])`
-/

namespace A078599.P7623078129767933227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061537 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A078599.P7623078129767933227

namespace A078599

/-- `A061537(∏{p}[n+1, #])` -/
def P7623078129767933227.Spec : Prop :=
  ∀ n, P7623078129767933227.a n = A078599 (n + 1)

end A078599

/-! ## A078599.P9980270635847048198

`∏{d}[sqrt(A078615(n+1)), #]`
-/

namespace A078599.P9980270635847048198
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A078615 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A078599.P9980270635847048198

namespace A078599

/-- `∏{d}[sqrt(A078615(n+1)), #]` -/
def P9980270635847048198.Spec : Prop :=
  ∀ n, (P9980270635847048198.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P3994399467217572336

`∏{d}[n+1, #^A008683(#)²]`
-/

namespace A078599.P3994399467217572336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (d : ℚ) ^ (A008683 d ^ 2 : ℤ)

end

end A078599.P3994399467217572336

namespace A078599

/-- `∏{d}[n+1, #^A008683(#)²]` -/
def P3994399467217572336.Spec : Prop :=
  ∀ n, P3994399467217572336.a n = (A078599 (n + 1) : ℚ)

end A078599

/-! ## A078599.P6920334325173125547

`∏{d}[∑{d}[n+1, #]-A326142(n+1), #]`
-/

namespace A078599.P6920334325173125547
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - A326142 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078599.P6920334325173125547

namespace A078599

/-- `∏{d}[∑{d}[n+1, #]-A326142(n+1), #]` -/
def P6920334325173125547.Spec : Prop :=
  ∀ n, (P6920334325173125547.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P1928340335654856427

`∏{p}[n+1, #]^A038548(∏{p}[n+1, #])`
-/

namespace A078599.P1928340335654856427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) ^ (A038548 (∏ p ∈ Nat.primeFactors (f2 n), p) : ℤ)

end

end A078599.P1928340335654856427

namespace A078599

/-- `∏{p}[n+1, #]^A038548(∏{p}[n+1, #])` -/
def P1928340335654856427.Spec : Prop :=
  ∀ n, P1928340335654856427.a n = (A078599 (n + 1) : ℚ)

end A078599

/-! ## A078599.P5681551377033515022

`∏{d}[A053166(A053166(n+1)), #]`
-/

namespace A078599.P5681551377033515022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053166 (A053166 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A078599.P5681551377033515022

namespace A078599

/-- `∏{d}[A053166(A053166(n+1)), #]` -/
def P5681551377033515022.Spec : Prop :=
  ∀ n, (P5681551377033515022.a n : ℤ) = A078599 (n + 1)

end A078599

/-! ## A078599.P1724138448546656460

`A007947(n+1)*A290479(n+1)`
-/

namespace A078599.P1724138448546656460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A290479 (n + 1)

end

end A078599.P1724138448546656460

namespace A078599

/-- `A007947(n+1)*A290479(n+1)` -/
def P1724138448546656460.Spec : Prop :=
  ∀ n, P1724138448546656460.a n = A078599 (n + 1)

end A078599

/-! ## A078599.P17335415564446626938

`A166140(n+1)*A166142(n+1)`
-/

namespace A078599.P17335415564446626938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166140 (n + 1) * A166142 (n + 1)

end

end A078599.P17335415564446626938

namespace A078599

/-- `A166140(n+1)*A166142(n+1)` -/
def P17335415564446626938.Spec : Prop :=
  ∀ n, P17335415564446626938.a n = A078599 (n + 1)

end A078599

/-! ## A078599.P18178688986125707381

`A166142(n+1)²*A014963(n+1)`
-/

namespace A078599.P18178688986125707381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166142 (n + 1) ^ 2 * A014963 (n + 1)

end

end A078599.P18178688986125707381

namespace A078599

/-- `A166142(n+1)²*A014963(n+1)` -/
def P18178688986125707381.Spec : Prop :=
  ∀ n, P18178688986125707381.a n = A078599 (n + 1)

end A078599

/-! ## A078599.P13990541211170773862

`A166140(n+1)*A166140(n+1)/A014963(n+1)`
-/

namespace A078599.P13990541211170773862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166140 (n + 1) * A166140 (n + 1) : ℚ) / (A014963 (n + 1) : ℚ)

end

end A078599.P13990541211170773862

namespace A078599

/-- `A166140(n+1)*A166140(n+1)/A014963(n+1)` -/
def P13990541211170773862.Spec : Prop :=
  ∀ n, P13990541211170773862.a n = (A078599 (n + 1) : ℚ)

end A078599

