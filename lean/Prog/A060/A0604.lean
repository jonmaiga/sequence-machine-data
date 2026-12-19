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
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A060400: In base ten, we try to get the digits 0,1,2,3,...,9,0,1,2,3,... in order only using a sequence of increasing primes and each time choosing the smallest prime that will give the desired digit.

The programs for A060400, there is no canonical definition to state claims against.
-/

/-! ## A060400.P8922569230328742858

`A060399(10+n)`
-/

namespace A060400.P8922569230328742858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060399 (10 + n)

end

end A060400.P8922569230328742858

/-! ## A060400.P11184457501888215596

`record[A060399(A020723(abs(1-n)))]`
-/

namespace A060400.P11184457501888215596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060399 (A020723 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060400.P11184457501888215596

/-! ## A060400.P17758198901226101263

`p?[A054977(n)*A060399(A020723(n))]`
-/

namespace A060400.P17758198901226101263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A060399 (A020723 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060400.P17758198901226101263

/-!
# A060401: a(n) = minimal m such that m>n, n divides m, n-1 divides m-1, n-2 divides m-2 and so on down to 1 divides m-n+1.

The programs for A060401, the canonical program `A060401.P17035692861748186501` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060401 has offset 1).

The definition of A060401 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060401.P17035692861748186501

`n+1+A003418(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060401

/-- `n+1+A003418(n+1)` -/
def P17035692861748186501.Spec : Prop :=
  ∀ n, P17035692861748186501.a n = A060401 (n + 1)

theorem P17035692861748186501.correct : P17035692861748186501.Spec := by
  intro n
  simp only [A060401, Nat.add_sub_cancel]

end A060401

/-! ## A060401.P6613006331513126002

`∑[1+Δ[lcm(n, a(n-1))]]` with `a(0)=0, a(1)=1`
-/

namespace A060401.P6613006331513126002
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  Nat.lcm n (f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060401.P6613006331513126002

namespace A060401

/-- `∑[1+Δ[lcm(n, a(n-1))]]` -/
def P6613006331513126002.Spec : Prop :=
  ∀ n, P6613006331513126002.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P7045182367943936351

`lcm(n+1, a(n-1)-n)+n+1` with `a(0)=2`
-/

namespace A060401.P7045182367943936351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Int.lcm (n + 1 : ℤ) ((a (n - 1) : ℤ) - (n : ℤ)) + (n + 1)

end

end A060401.P7045182367943936351

namespace A060401

/-- `lcm(n+1, a(n-1)-n)+n+1` -/
def P7045182367943936351.Spec : Prop :=
  ∀ n, (P7045182367943936351.a n : ℤ) = A060401 (n + 1)

end A060401

/-! ## A060401.P3293990809591383410

`∏[ceil((n+1)*∏{p}[n+1, #/(n+1)])]+n+1`
-/

namespace A060401.P3293990809591383410
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f2 n), (p : ℚ) / (n + 1 : ℚ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A060401.P3293990809591383410

namespace A060401

/-- `∏[ceil((n+1)*∏{p}[n+1, #/(n+1)])]+n+1` -/
def P3293990809591383410.Spec : Prop :=
  ∀ n, P3293990809591383410.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P10058491686932680285

`∏[ceil((n+1)/∏{p}[n+1, (n+1)/#])]+1+n`
-/

namespace A060401.P10058491686932680285
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (∏ p ∈ Nat.primeFactors (f2 n), (n + 1 : ℚ) / (p : ℚ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1 + (n : ℤ)

end

end A060401.P10058491686932680285

namespace A060401

/-- `∏[ceil((n+1)/∏{p}[n+1, (n+1)/#])]+1+n` -/
def P10058491686932680285.Spec : Prop :=
  ∀ n, P10058491686932680285.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P1966928987632492873

`A065500(n+1)+1`
-/

namespace A060401.P1966928987632492873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065500 (n + 1) + 1

end

end A060401.P1966928987632492873

namespace A060401

/-- `A065500(n+1)+1` -/
def P1966928987632492873.Spec : Prop :=
  ∀ n, P1966928987632492873.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P12705774689532551577

`A195507(n+2)-1`
-/

namespace A060401.P12705774689532551577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195507 (n + 2) - 1

end

end A060401.P12705774689532551577

namespace A060401

/-- `A195507(n+2)-1` -/
def P12705774689532551577.Spec : Prop :=
  ∀ n, P12705774689532551577.a n = A060401 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12705774689532551577.correct : P12705774689532551577.Spec := by
  intro n
  simp only [A060401, Nat.add_sub_cancel, A060401.P12705774689532551577.a, A060401.P17035692861748186501.a, A003418, A003418.P6976248655893080794.a, A195507, A195507.P13812271573965113829.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060401

/-! ## A060401.P5762144363637457676

`A075059(n+1)+n`
-/

namespace A060401.P5762144363637457676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075059 (n + 1) + (n : ℤ)

end

end A060401.P5762144363637457676

namespace A060401

/-- `A075059(n+1)+n` -/
def P5762144363637457676.Spec : Prop :=
  ∀ n, P5762144363637457676.a n = A060401 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5762144363637457676.correct : P5762144363637457676.Spec := by
  intro n
  simp only [A060401, Nat.add_sub_cancel, A060401.P5762144363637457676.a, A060401.P17035692861748186501.a, A003418, A003418.P6976248655893080794.a, A075059, A075059.P13005941669399506084.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060401

/-! ## A060401.P14588036005573132094

`A070198(n)+2+n`
-/

namespace A060401.P14588036005573132094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070198 n + 2 + (n : ℤ)

end

end A060401.P14588036005573132094

namespace A060401

/-- `A070198(n)+2+n` -/
def P14588036005573132094.Spec : Prop :=
  ∀ n, P14588036005573132094.a n = A060401 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14588036005573132094.correct : P14588036005573132094.Spec := by
  intro n
  simp only [A060401, Nat.add_sub_cancel, A060401.P14588036005573132094.a, A060401.P17035692861748186501.a, A003418, A003418.P6976248655893080794.a, A070198, A070198.P18115024891889206898.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060401

/-! ## A060401.P3854722525206261483

`Δ[A173185(n)+∑[n]]`
-/

namespace A060401.P3854722525206261483
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173185 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060401.P3854722525206261483

namespace A060401

/-- `Δ[A173185(n)+∑[n]]` -/
def P3854722525206261483.Spec : Prop :=
  ∀ n, P3854722525206261483.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P11340956896413860359

`Δ[A236856(n)+∑[n]]`
-/

namespace A060401.P11340956896413860359
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236856 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060401.P11340956896413860359

namespace A060401

/-- `Δ[A236856(n)+∑[n]]` -/
def P11340956896413860359.Spec : Prop :=
  ∀ n, P11340956896413860359.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P10216491247904339100

`∑[A119944(n)+1]+1`
-/

namespace A060401.P10216491247904339100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119944 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A060401.P10216491247904339100

namespace A060401

/-- `∑[A119944(n)+1]+1` -/
def P10216491247904339100.Spec : Prop :=
  ∀ n, P10216491247904339100.a n = A060401 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10216491247904339100.correct : P10216491247904339100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060401] [A060401.P10216491247904339100.f1, A060401.P10216491247904339100.a, A060401.P17035692861748186501.a] [A003418, A003418.P6976248655893080794.a, A119944, A119944.P17068462013719077516.a]

end A060401

/-! ## A060401.P9689881724857627558

`∏[A014963(n+1)]+1+n`
-/

namespace A060401.P9689881724857627558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1 + (n : ℤ)

end

end A060401.P9689881724857627558

namespace A060401

/-- `∏[A014963(n+1)]+1+n` -/
def P9689881724857627558.Spec : Prop :=
  ∀ n, P9689881724857627558.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P7727664058890462609

`(n+1)*(A002944(n+1)+1)`
-/

namespace A060401.P7727664058890462609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A002944 (n + 1) + 1)

end

end A060401.P7727664058890462609

namespace A060401

/-- `(n+1)*(A002944(n+1)+1)` -/
def P7727664058890462609.Spec : Prop :=
  ∀ n, P7727664058890462609.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P469383356842390158

`A139550(2*(n+1))+n+1`
-/

namespace A060401.P469383356842390158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139550 (2 * (n + 1)) + (n + 1 : ℤ)

end

end A060401.P469383356842390158

namespace A060401

/-- `A139550(2*(n+1))+n+1` -/
def P469383356842390158.Spec : Prop :=
  ∀ n, P469383356842390158.a n = A060401 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P469383356842390158.correct : P469383356842390158.Spec := by
  sequence_tactic Tactics.window7_closers_references [A060401] [A060401.P469383356842390158.a, A060401.P17035692861748186501.a] [A003418, A003418.P6976248655893080794.a, A139550, A139550.P7288531121830713770.a]

end A060401

/-! ## A060401.P11057237158337220534

`A051426(n+1)/2+n+1`
-/

namespace A060401.P11057237158337220534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051426 (n + 1) : ℚ) / 2 + (n + 1 : ℚ)

end

end A060401.P11057237158337220534

namespace A060401

/-- `A051426(n+1)/2+n+1` -/
def P11057237158337220534.Spec : Prop :=
  ∀ n, P11057237158337220534.a n = (A060401 (n + 1) : ℚ)

end A060401

/-! ## A060401.P9382062976632049024

`∏[A166260(∏{p}[n+1, #])+1]+n+1`
-/

namespace A060401.P9382062976632049024
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166260 (∏ p ∈ Nat.primeFactors (f2 n), p) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A060401.P9382062976632049024

namespace A060401

/-- `∏[A166260(∏{p}[n+1, #])+1]+n+1` -/
def P9382062976632049024.Spec : Prop :=
  ∀ n, P9382062976632049024.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P7525605073076701632

`∑[ceil(Δ[a(n-1)*A014963(n)])]+2+n` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A060401.P7525605073076701632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) * A014963 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 + (n : ℤ)

end

end A060401.P7525605073076701632

namespace A060401

/-- `∑[ceil(Δ[a(n-1)*A014963(n)])]+2+n` -/
def P7525605073076701632.Spec : Prop :=
  ∀ n, P7525605073076701632.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P15331856727808235375

`A059794(n+1)+A005126(n)`
-/

namespace A060401.P15331856727808235375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059794 (n + 1) + A005126 n

end

end A060401.P15331856727808235375

namespace A060401

/-- `A059794(n+1)+A005126(n)` -/
def P15331856727808235375.Spec : Prop :=
  ∀ n, P15331856727808235375.a n = A060401 (n + 1)

end A060401

/-! ## A060401.P11673109352369092402

`Δ[A000217(n)-(1-A236856(n))]`
-/

namespace A060401.P11673109352369092402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n - (1 - A236856 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060401.P11673109352369092402

namespace A060401

/-- `Δ[A000217(n)-(1-A236856(n))]` -/
def P11673109352369092402.Spec : Prop :=
  ∀ n, P11673109352369092402.a n = A060401 (n + 1)

end A060401

/-!
# A060404: G.f.: Sum_{k >= 1} (phi(k)/k)*log(1-f(x^k)), where f(x) = (1 - sqrt(1 - 4*x)) / (2*x) - 1 is the g.f. for the Catalan numbers (A000108) C_1, C_2, C_3, ...

The programs for A060404, there is no canonical definition to state claims against.
-/

/-! ## A060404.P12651429284820311921

`∑{d}[n, A131764(#)-A022553(#)]`
-/

namespace A060404.P12651429284820311921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A131764 d - A022553 d)

end

end A060404.P12651429284820311921

/-! ## A060404.P14439360180410265834

`A110654(A001868(n))-A003239(n)`
-/

namespace A060404.P14439360180410265834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A001868 n).toNat - A003239 n

end

end A060404.P14439360180410265834

/-! ## A060404.P7251019179068379193

`∑[A247911(A148833(n))]-1`
-/

namespace A060404.P7251019179068379193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (A148833 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A060404.P7251019179068379193

/-!
# A060405: Sum of n-th Lucas number (A000032(n)) and n-th Pell number (A000129(n)).

The programs for A060405, the canonical program `A060405.P7753130245005528158` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060405 has offset 0).

The definition of A060405 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060405.P17459175635566825290

`ogf((2-4x-x^2)/(1-3x+3x^3+x^4))`
-/

namespace A060405.P17459175635566825290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, -1] [1, -3, 0, 3, 1] n

end

end A060405.P17459175635566825290

namespace A060405

/-- `ogf((2-4x-x^2)/(1-3x+3x^3+x^4))` -/
def P17459175635566825290.Spec : Prop :=
  ∀ n, P17459175635566825290.a n = A060405 n

/-- Found by the tactic `generating_function`. -/
theorem P17459175635566825290.correct : P17459175635566825290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060405, Nat.add_sub_cancel, A060405.P17459175635566825290.a, A060405.P7753130245005528158.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060405

/-! ## A060405.P7753130245005528158

`3*a(n-1)-3*a(n-3)-a(n-4)` with `a(0)=2, a(1)=2, a(2)=5, a(3)=9`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060405

/-- `3*a(n-1)-3*a(n-3)-a(n-4)` -/
def P7753130245005528158.Spec : Prop :=
  ∀ n, P7753130245005528158.a n = A060405 n

theorem P7753130245005528158.correct : P7753130245005528158.Spec := by
  intro n
  simp only [A060405]

end A060405

/-! ## A060405.P16119641240945214844

`A000129(n)+A000032(n)`
-/

namespace A060405.P16119641240945214844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n + A000032 n

end

end A060405.P16119641240945214844

namespace A060405

/-- `A000129(n)+A000032(n)` -/
def P16119641240945214844.Spec : Prop :=
  ∀ n, P16119641240945214844.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16119641240945214844.correct : P16119641240945214844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P16119641240945214844.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A000129, A000129.P3563729298025900801.a]

end A060405

/-! ## A060405.P1471338818846163292

`A000032(n)+∑{#}[n, C(n, 2*#+1)*2^#]`
-/

namespace A060405.P1471338818846163292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k : ℕ) : ℤ)

end

end A060405.P1471338818846163292

namespace A060405

/-- `A000032(n)+∑{#}[n, C(n, 2*#+1)*2^#]` -/
def P1471338818846163292.Spec : Prop :=
  ∀ n, P1471338818846163292.a n = A060405 n

end A060405

/-! ## A060405.P715790365375739773

`∑{#}[n, C(n, 2*#+1)*2^#]+Δ[A001610(n)]`
-/

namespace A060405.P715790365375739773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A060405.P715790365375739773

namespace A060405

/-- `∑{#}[n, C(n, 2*#+1)*2^#]+Δ[A001610(n)]` -/
def P715790365375739773.Spec : Prop :=
  ∀ n, P715790365375739773.a n = A060405 n

end A060405

/-! ## A060405.P10050934124781403854

`∑{#}[n, C(n, 2*#+1)*2^#]+A001612(n)-1`
-/

namespace A060405.P10050934124781403854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k : ℕ) : ℤ) + (A001612 n - 1)

end

end A060405.P10050934124781403854

namespace A060405

/-- `∑{#}[n, C(n, 2*#+1)*2^#]+A001612(n)-1` -/
def P10050934124781403854.Spec : Prop :=
  ∀ n, P10050934124781403854.a n = A060405 n

end A060405

/-! ## A060405.P11076661760212342525

`A118658(n)+A001932(n)`
-/

namespace A060405.P11076661760212342525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A001932 n

end

end A060405.P11076661760212342525

namespace A060405

/-- `A118658(n)+A001932(n)` -/
def P11076661760212342525.Spec : Prop :=
  ∀ n, P11076661760212342525.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11076661760212342525.correct : P11076661760212342525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P11076661760212342525.a, A060405.P7753130245005528158.a] [A001932, A001932.P5972703990113433722.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a, A000129, A000129.P3563729298025900801.a]

end A060405

/-! ## A060405.P10385973918457932115

`A111954(n)+A098600(n)`
-/

namespace A060405.P10385973918457932115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111954 n + A098600 n

end

end A060405.P10385973918457932115

namespace A060405

/-- `A111954(n)+A098600(n)` -/
def P10385973918457932115.Spec : Prop :=
  ∀ n, P10385973918457932115.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10385973918457932115.correct : P10385973918457932115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P10385973918457932115.a, A060405.P7753130245005528158.a] [A098600, A098600.P9313807844199052119.a, A111954, A111954.P2161245122123074090.a, A000129, A000129.P3563729298025900801.a]

end A060405

/-! ## A060405.P16328495250062522099

`A000129(n)+Δ[A001610(n)]`
-/

namespace A060405.P16328495250062522099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n + (f1 (n + 1) - f1 n)

end

end A060405.P16328495250062522099

namespace A060405

/-- `A000129(n)+Δ[A001610(n)]` -/
def P16328495250062522099.Spec : Prop :=
  ∀ n, P16328495250062522099.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16328495250062522099.correct : P16328495250062522099.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P16328495250062522099.f1, A060405.P16328495250062522099.a, A060405.P7753130245005528158.a] [A000129, A000129.P3563729298025900801.a, A001610, A001610.P768124038299274592.a]

end A060405

/-! ## A060405.P2948089027582550193

`A118658(n+2)+A006684(n)`
-/

namespace A060405.P2948089027582550193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (n + 2) + A006684 n

end

end A060405.P2948089027582550193

namespace A060405

/-- `A118658(n+2)+A006684(n)` -/
def P2948089027582550193.Spec : Prop :=
  ∀ n, P2948089027582550193.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2948089027582550193.correct : P2948089027582550193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P2948089027582550193.a, A060405.P7753130245005528158.a] [A006684, A006684.P7042112945782024441.a, A118658, A118658.P8652943087803871292.a]

end A060405

/-! ## A060405.P12772093762947766502

`A000032(n)+A174191(n)-1`
-/

namespace A060405.P12772093762947766502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A174191 n - 1)

end

end A060405.P12772093762947766502

namespace A060405

/-- `A000032(n)+A174191(n)-1` -/
def P12772093762947766502.Spec : Prop :=
  ∀ n, P12772093762947766502.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12772093762947766502.correct : P12772093762947766502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P12772093762947766502.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A174191, A174191.P2126176400558335772.a]

end A060405

/-! ## A060405.P17011942048654349765

`A000032(n)-A176981(n+1)`
-/

namespace A060405.P17011942048654349765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - A176981 (n + 1)

end

end A060405.P17011942048654349765

namespace A060405

/-- `A000032(n)-A176981(n+1)` -/
def P17011942048654349765.Spec : Prop :=
  ∀ n, P17011942048654349765.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17011942048654349765.correct : P17011942048654349765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P17011942048654349765.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A176981, A176981.P6976193817335462170.a]

end A060405

/-! ## A060405.P18107070753486161762

`A163733(n+3)+A006684(n)`
-/

namespace A060405.P18107070753486161762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 (n + 3) + A006684 n

end

end A060405.P18107070753486161762

namespace A060405

/-- `A163733(n+3)+A006684(n)` -/
def P18107070753486161762.Spec : Prop :=
  ∀ n, P18107070753486161762.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18107070753486161762.correct : P18107070753486161762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P18107070753486161762.a, A060405.P7753130245005528158.a] [A006684, A006684.P7042112945782024441.a, A163733, A163733.P10566443872996321996.a]

end A060405

/-! ## A060405.P1868180871937135135

`A001612(n)+A174191(n)-2`
-/

namespace A060405.P1868180871937135135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n + (A174191 n - 2)

end

end A060405.P1868180871937135135

namespace A060405

/-- `A001612(n)+A174191(n)-2` -/
def P1868180871937135135.Spec : Prop :=
  ∀ n, P1868180871937135135.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1868180871937135135.correct : P1868180871937135135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P1868180871937135135.a, A060405.P7753130245005528158.a] [A001612, A001612.P7920110830441227794.a, A174191, A174191.P2126176400558335772.a]

end A060405

/-! ## A060405.P7828842202847203557

`A002965(2*n)+A000032(n)`
-/

namespace A060405.P7828842202847203557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (2 * n) + A000032 n

end

end A060405.P7828842202847203557

namespace A060405

/-- `A002965(2*n)+A000032(n)` -/
def P7828842202847203557.Spec : Prop :=
  ∀ n, P7828842202847203557.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7828842202847203557.correct : P7828842202847203557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P7828842202847203557.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A002965, A002965.P15097078351005189053.a]

end A060405

/-! ## A060405.P1130310551629559609

`A135153(2*n)+A000032(n)`
-/

namespace A060405.P1130310551629559609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135153 (2 * n) + A000032 n

end

end A060405.P1130310551629559609

namespace A060405

/-- `A135153(2*n)+A000032(n)` -/
def P1130310551629559609.Spec : Prop :=
  ∀ n, P1130310551629559609.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1130310551629559609.correct : P1130310551629559609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P1130310551629559609.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A135153, A135153.P17321168764094808209.a]

end A060405

/-! ## A060405.P7853567337646388306

`A228748(n)+2*A000032(n)`
-/

namespace A060405.P7853567337646388306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228748 n + 2 * A000032 n

end

end A060405.P7853567337646388306

namespace A060405

/-- `A228748(n)+2*A000032(n)` -/
def P7853567337646388306.Spec : Prop :=
  ∀ n, P7853567337646388306.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7853567337646388306.correct : P7853567337646388306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P7853567337646388306.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A228748, A228748.P8566336891877325496.a, A000129, A000129.P3563729298025900801.a]

end A060405

/-! ## A060405.P13412708598246313841

`A249576(3*n)+A000032(n)`
-/

namespace A060405.P13412708598246313841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (3 * n) + A000032 n

end

end A060405.P13412708598246313841

namespace A060405

/-- `A249576(3*n)+A000032(n)` -/
def P13412708598246313841.Spec : Prop :=
  ∀ n, P13412708598246313841.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13412708598246313841.correct : P13412708598246313841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P13412708598246313841.a, A060405.P7753130245005528158.a] [A000032, A000032.P8352177345629330861.a, A249576, A249576.P1518874828092032459.a]

end A060405

/-! ## A060405.P5613528515152015353

`A116560(6*n)+A000032(n)`
-/

namespace A060405.P5613528515152015353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (6 * n) + A000032 n

end

end A060405.P5613528515152015353

namespace A060405

/-- `A116560(6*n)+A000032(n)` -/
def P5613528515152015353.Spec : Prop :=
  ∀ n, P5613528515152015353.a n = A060405 n

end A060405

/-! ## A060405.P10628771814304826178

`A006684(n)+A000045(n+1)+A000045(n+1)`
-/

namespace A060405.P10628771814304826178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006684 n + A000045 (n + 1) + A000045 (n + 1)

end

end A060405.P10628771814304826178

namespace A060405

/-- `A006684(n)+A000045(n+1)+A000045(n+1)` -/
def P10628771814304826178.Spec : Prop :=
  ∀ n, P10628771814304826178.a n = A060405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10628771814304826178.correct : P10628771814304826178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060405] [A060405.P10628771814304826178.a, A060405.P7753130245005528158.a] [A000045, A000045.P11838749114346432762.a, A006684, A006684.P7042112945782024441.a]

end A060405

/-!
# A060409: In the '3x+1' problem, take the sequence of starting values which set new records for the highest point of the trajectory before reaching 1 (A006884); sequence gives associated "dropping time", number of steps to reach a lower value than the start.

The programs for A060409, there is no canonical definition to state claims against.
-/

/-! ## A060409.P8802337128365573385

`A126241(A006884(2+n))`
-/

namespace A060409.P8802337128365573385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126241 (A006884 (2 + n)).toNat

end

end A060409.P8802337128365573385

/-!
# A060410: In the '3x+1' problem, take the sequence of starting values which set new records for the highest point of the trajectory before reaching 1 (A006884); sequence gives associated maximal value reached in the trajectory with that start.

The programs for A060410, there is no canonical definition to state claims against.
-/

/-! ## A060410.P4742626883621159546

`A336994(2+n)/2`
-/

namespace A060410.P4742626883621159546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336994 (2 + n) : ℚ) / 2

end

end A060410.P4742626883621159546

/-! ## A060410.P3840723546234261999

`lcm(2, A006885(n+2)/2)`
-/

namespace A060410.P3840723546234261999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (SequenceMachineLib.roundAway ((A006885 (n + 2) : ℚ) / 2))

end

end A060410.P3840723546234261999

/-! ## A060410.P2294260922656140405

`A000007(n)+A006885(n+2)/2`
-/

namespace A060410.P2294260922656140405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000007 n : ℚ) + (A006885 (n + 2) : ℚ) / 2

end

end A060410.P2294260922656140405

/-! ## A060410.P3890639198523247187

`A006885(n+2)/(A019426(2*n)+1)`
-/

namespace A060410.P3890639198523247187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A019426 (2 * n) + 1 : ℚ)

end

end A060410.P3890639198523247187

/-! ## A060410.P16973007322605689502

`A006885(n+2)/A020639(A025586(n+1))`
-/

namespace A060410.P16973007322605689502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A020639 (A025586 (n + 1)).toNat : ℚ)

end

end A060410.P16973007322605689502

/-! ## A060410.P16191207347620658896

`A006885(n+2)/A020639(A033496(n+1))`
-/

namespace A060410.P16191207347620658896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A020639 (A033496 (n + 1)).toNat : ℚ)

end

end A060410.P16191207347620658896

/-! ## A060410.P8973596357482386552

`A006885(n+2)/A014963(A165825(n+1))`
-/

namespace A060410.P8973596357482386552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A014963 (A165825 (n + 1)).toNat : ℚ)

end

end A060410.P8973596357482386552

/-! ## A060410.P12434321298792506182

`A006885(n+2)/A020639(A176869(n+1))`
-/

namespace A060410.P12434321298792506182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A020639 (A176869 (n + 1)).toNat : ℚ)

end

end A060410.P12434321298792506182

/-! ## A060410.P8164732551340023620

`A006885(n+2)/A020639(A222562(n+1))`
-/

namespace A060410.P8164732551340023620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A020639 (A222562 (n + 1)).toNat : ℚ)

end

end A060410.P8164732551340023620

/-! ## A060410.P9846757272710350162

`A006885(n+2)/A020639(A270570(n+2))`
-/

namespace A060410.P9846757272710350162
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006885 (n + 2) : ℚ) / (A020639 (A270570 (n + 2)).toNat : ℚ)

end

end A060410.P9846757272710350162

/-!
# A060412: In the '3x+1' problem, these values for the starting value set new records for the "dropping time", number of steps to reach a lower value than the start.

The programs for A060412, there is no canonical definition to state claims against.
-/

/-! ## A060412.P1399914797484894243

`A122442(record[A122458(n)+1])`
-/

namespace A060412.P1399914797484894243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122458 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122442 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A060412.P1399914797484894243

/-!
# A060413: In the '3x+1' problem, take the sequence of starting values which set new records for the "dropping time" (A060412); sequence gives associated dropping times.

The programs for A060413, there is no canonical definition to state claims against.
-/

/-! ## A060413.P7277813385969115555

`record[gcd(A060409(n+1), A318715(2*n+5))]`
-/

namespace A060413.P7277813385969115555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060409 (n + 1)) (A318715 (2 * n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060413.P7277813385969115555

/-! ## A060413.P10301608771102981007

`A310901(eq[A310808(n), A310908(n)])`
-/

namespace A060413.P10301608771102981007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310808 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310901 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A060413.P10301608771102981007

/-!
# A060414: In the '3x+1' problem, take the sequence of starting values which set new records for the "dropping time" (A060412); sequence gives associated maximal value reached in the trajectory with that start.

The programs for A060414, there is no canonical definition to state claims against.
-/

/-! ## A060414.P16035291133730704830

`A056959((C(2*n, 2)+n^(n+1))*(n+1)+2)/2`
-/

namespace A060414.P16035291133730704830
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056959 ((Nat.choose (2 * n) 2 + n ^ (n + 1)) * (n + 1) + 2) : ℚ) / 2

end

end A060414.P16035291133730704830

/-!
# A060416: a(n) = n*4^n - 1, with a(0) = 1.

The programs for A060416, the canonical program `A060416.P4416620874580684175` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060416 has offset 0).

The definition of A060416 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060416.P4416620874580684175

`abs(n*4^n-1)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060416

/-- `abs(n*4^n-1)` -/
def P4416620874580684175.Spec : Prop :=
  ∀ n, P4416620874580684175.a n = A060416 n

theorem P4416620874580684175.correct : P4416620874580684175.Spec := by
  intro n
  simp only [A060416]

end A060416

/-! ## A060416.P14472220983271880169

`ogf((1-6x+28x^2-32x^3)/(1-9x+24x^2-16x^3))`
-/

namespace A060416.P14472220983271880169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 28, -32] [1, -9, 24, -16] n

end

end A060416.P14472220983271880169

namespace A060416

/-- `ogf((1-6x+28x^2-32x^3)/(1-9x+24x^2-16x^3))` -/
def P14472220983271880169.Spec : Prop :=
  ∀ n, P14472220983271880169.a n = A060416 n

end A060416

/-! ## A060416.P4661023297377540817

`9*a(n-1)-24*a(n-2)+16*a(n-3)` with `a(0)=1, a(1)=3, a(2)=31, a(3)=191`
-/

namespace A060416.P4661023297377540817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 31, 191] fun n a =>
  9 * a (n - 1) - 24 * a (n - 2) + 16 * a (n - 3)

end

end A060416.P4661023297377540817

namespace A060416

/-- `9*a(n-1)-24*a(n-2)+16*a(n-3)` -/
def P4661023297377540817.Spec : Prop :=
  ∀ n, P4661023297377540817.a n = A060416 n

end A060416

/-! ## A060416.P6441238456536878611

`floor(acot(n)²)+n*4^n-1`
-/

namespace A060416.P6441238456536878611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) ^ 2⌋ + (n * 4 ^ n : ℤ) - 1

end

end A060416.P6441238456536878611

namespace A060416

/-- `floor(acot(n)²)+n*4^n-1` -/
def P6441238456536878611.Spec : Prop :=
  ∀ n, P6441238456536878611.a n = A060416 n

end A060416

/-! ## A060416.P2535702149208997713

`n*4^n-a(n-1)%2` with `a(0)=1`
-/

namespace A060416.P2535702149208997713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n * 4 ^ n : ℤ) - Int.tmod (a (n - 1)) 2

end

end A060416.P2535702149208997713

namespace A060416

/-- `n*4^n-a(n-1)%2` -/
def P2535702149208997713.Spec : Prop :=
  ∀ n, P2535702149208997713.a n = A060416 n

end A060416

/-! ## A060416.P15285277036230880895

`n*4^n-gcd(2, a(n-1))` with `a(0)=1`
-/

namespace A060416.P15285277036230880895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n * 4 ^ n : ℤ) - (Int.gcd 2 (a (n - 1)) : ℤ)

end

end A060416.P15285277036230880895

namespace A060416

/-- `n*4^n-gcd(2, a(n-1))` -/
def P15285277036230880895.Spec : Prop :=
  ∀ n, P15285277036230880895.a n = A060416 n

end A060416

/-! ## A060416.P11197614984181933419

`or(n*4^n-1, floor((3*n-2)/a(n-1)))` with `a(0)=1`
-/

namespace A060416.P11197614984181933419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor ((n * 4 ^ n : ℤ) - 1) ⌊((3 * n : ℤ) - 2 : ℚ) / (a (n - 1) : ℚ)⌋

end

end A060416.P11197614984181933419

namespace A060416

/-- `or(n*4^n-1, floor((3*n-2)/a(n-1)))` -/
def P11197614984181933419.Spec : Prop :=
  ∀ n, P11197614984181933419.a n = A060416 n

end A060416

/-! ## A060416.P18042011264682490099

`record[A087323(n)^(n%2)]`
-/

namespace A060416.P18042011264682490099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087323 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060416.P18042011264682490099

namespace A060416

/-- `record[A087323(n)^(n%2)]` -/
def P18042011264682490099.Spec : Prop :=
  ∀ n, P18042011264682490099.a n = A060416 n

end A060416

/-! ## A060416.P17959613065568194102

`2*A129952(2*n)-1`
-/

namespace A060416.P17959613065568194102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129952 (2 * n) - 1

end

end A060416.P17959613065568194102

namespace A060416

/-- `2*A129952(2*n)-1` -/
def P17959613065568194102.Spec : Prop :=
  ∀ n, P17959613065568194102.a n = A060416 n

end A060416

/-! ## A060416.P1970451331568471982

`A153881(n+1)+n*4^n`
-/

namespace A060416.P1970451331568471982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1) + (n * 4 ^ n : ℤ)

end

end A060416.P1970451331568471982

namespace A060416

/-- `A153881(n+1)+n*4^n` -/
def P1970451331568471982.Spec : Prop :=
  ∀ n, P1970451331568471982.a n = A060416 n

end A060416

/-! ## A060416.P9548143873857196808

`or(1, A087323(A004273(n)))`
-/

namespace A060416.P9548143873857196808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A087323 (A004273 n).toNat)

end

end A060416.P9548143873857196808

namespace A060416

/-- `or(1, A087323(A004273(n)))` -/
def P9548143873857196808.Spec : Prop :=
  ∀ n, P9548143873857196808.a n = A060416 n

end A060416

/-! ## A060416.P17965481586305717382

`A018215(n)-A158388(n)`
-/

namespace A060416.P17965481586305717382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018215 n - A158388 n

end

end A060416.P17965481586305717382

namespace A060416

/-- `A018215(n)-A158388(n)` -/
def P17965481586305717382.Spec : Prop :=
  ∀ n, P17965481586305717382.a n = A060416 n

end A060416

/-! ## A060416.P14950412129410112527

`A165326(2*n)+A018215(n)`
-/

namespace A060416.P14950412129410112527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 (2 * n) + A018215 n

end

end A060416.P14950412129410112527

namespace A060416

/-- `A165326(2*n)+A018215(n)` -/
def P14950412129410112527.Spec : Prop :=
  ∀ n, P14950412129410112527.a n = A060416 n

end A060416

/-! ## A060416.P556604953182702003

`record[Δ[A001787(A141310(n)-1)]]`
-/

namespace A060416.P556604953182702003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (A141310 n - 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060416.P556604953182702003

namespace A060416

/-- `record[Δ[A001787(A141310(n)-1)]]` -/
def P556604953182702003.Spec : Prop :=
  ∀ n, P556604953182702003.a n = A060416 n

end A060416

/-! ## A060416.P13255084450025544810

`or(n*A103454(n), A103454(n))`
-/

namespace A060416.P13255084450025544810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) * A103454 n) (A103454 n)

end

end A060416.P13255084450025544810

namespace A060416

/-- `or(n*A103454(n), A103454(n))` -/
def P13255084450025544810.Spec : Prop :=
  ∀ n, P13255084450025544810.a n = A060416 n

end A060416

/-! ## A060416.P3116766066642891341

`n*A000079(n)²-A158388(n)`
-/

namespace A060416.P3116766066642891341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000079 n ^ 2 - A158388 n

end

end A060416.P3116766066642891341

namespace A060416

/-- `n*A000079(n)²-A158388(n)` -/
def P3116766066642891341.Spec : Prop :=
  ∀ n, P3116766066642891341.a n = A060416 n

end A060416

/-! ## A060416.P11723009729985349569

`(1-A018215(n))*A153881(n+1)`
-/

namespace A060416.P11723009729985349569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A018215 n) * A153881 (n + 1)

end

end A060416.P11723009729985349569

namespace A060416

/-- `(1-A018215(n))*A153881(n+1)` -/
def P11723009729985349569.Spec : Prop :=
  ∀ n, P11723009729985349569.a n = A060416 n

end A060416

/-! ## A060416.P5991803668083774468

`A260196(2*n)+A001787(2*n)`
-/

namespace A060416.P5991803668083774468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 (2 * n) + A001787 (2 * n)

end

end A060416.P5991803668083774468

namespace A060416

/-- `A260196(2*n)+A001787(2*n)` -/
def P5991803668083774468.Spec : Prop :=
  ∀ n, P5991803668083774468.a n = A060416 n

end A060416

/-! ## A060416.P2829046512115302235

`A005183(2*n)-A249441(4*n)`
-/

namespace A060416.P2829046512115302235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005183 (2 * n) - A249441 (4 * n)

end

end A060416.P2829046512115302235

namespace A060416

/-- `A005183(2*n)-A249441(4*n)` -/
def P2829046512115302235.Spec : Prop :=
  ∀ n, P2829046512115302235.a n = A060416 n

end A060416

/-! ## A060416.P6088576408025844998

`n*A099430(2*n)-A158388(n)`
-/

namespace A060416.P6088576408025844998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A099430 (2 * n) - A158388 n

end

end A060416.P6088576408025844998

namespace A060416

/-- `n*A099430(2*n)-A158388(n)` -/
def P6088576408025844998.Spec : Prop :=
  ∀ n, P6088576408025844998.a n = A060416 n

end A060416

/-!
# A060417: Number of different decimal digits in n-th prime.

The programs for A060417, the canonical program `A060417.P7466247361308045604` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060417 has offset 1).

The definition of A060417 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060417.P7466247361308045604

`A043537(Δ[A007504(n)])`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A060417

/-- `A043537(Δ[A007504(n)])` -/
def P7466247361308045604.Spec : Prop :=
  ∀ n, P7466247361308045604.a n = A060417 (n + 1)

theorem P7466247361308045604.correct : P7466247361308045604.Spec := by
  intro n
  simp only [A060417, Nat.add_sub_cancel]

end A060417

/-! ## A060417.P14906672532505849431

`A254315(Δ[A007504(n)])`
-/

namespace A060417.P14906672532505849431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254315 (f1 (n + 1) - f1 n).toNat

end

end A060417.P14906672532505849431

namespace A060417

/-- `A254315(Δ[A007504(n)])` -/
def P14906672532505849431.Spec : Prop :=
  ∀ n, P14906672532505849431.a n = A060417 (n + 1)

end A060417

/-! ## A060417.P259737031777834830

`A043562(A028906(n+1))`
-/

namespace A060417.P259737031777834830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A028906 (n + 1)).toNat

end

end A060417.P259737031777834830

namespace A060417

/-- `A043562(A028906(n+1))` -/
def P259737031777834830.Spec : Prop :=
  ∀ n, P259737031777834830.a n = A060417 (n + 1)

end A060417

/-! ## A060417.P11574713188958036676

`A043538(A031216(n+1))`
-/

namespace A060417.P11574713188958036676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043538 (A031216 (n + 1)).toNat

end

end A060417.P11574713188958036676

namespace A060417

/-- `A043538(A031216(n+1))` -/
def P11574713188958036676.Spec : Prop :=
  ∀ n, P11574713188958036676.a n = A060417 (n + 1)

end A060417

/-! ## A060417.P7184509740900221460

`A043539(A031344(n+1))`
-/

namespace A060417.P7184509740900221460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043539 (A031344 (n + 1)).toNat

end

end A060417.P7184509740900221460

namespace A060417

/-- `A043539(A031344(n+1))` -/
def P7184509740900221460.Spec : Prop :=
  ∀ n, P7184509740900221460.a n = A060417 (n + 1)

end A060417

/-! ## A060417.P5789349824718314527

`A043540(A031345(n+1))`
-/

namespace A060417.P5789349824718314527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043540 (A031345 (n + 1)).toNat

end

end A060417.P5789349824718314527

namespace A060417

/-- `A043540(A031345(n+1))` -/
def P5789349824718314527.Spec : Prop :=
  ∀ n, P5789349824718314527.a n = A060417 (n + 1)

end A060417

/-! ## A060417.P335697901632235922

`A076489(A142342(n+1))`
-/

namespace A060417.P335697901632235922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076489 (A142342 (n + 1)).toNat

end

end A060417.P335697901632235922

namespace A060417

/-- `A076489(A142342(n+1))` -/
def P335697901632235922.Spec : Prop :=
  ∀ n, P335697901632235922.a n = A060417 (n + 1)

end A060417

/-! ## A060417.P10054921846464693845

`ceil(sqrt(A168353(n+1)))`
-/

namespace A060417.P10054921846464693845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A168353 (n + 1) : ℝ)⌉

end

end A060417.P10054921846464693845

namespace A060417

/-- `ceil(sqrt(A168353(n+1)))` -/
def P10054921846464693845.Spec : Prop :=
  ∀ n, P10054921846464693845.a n = A060417 (n + 1)

end A060417

/-!
# A060418: Largest decimal digit in n-th prime.

The programs for A060418, there is no canonical definition to state claims against.
-/

/-! ## A060418.P6548470178971176888

`A127354(1+n)%10`
-/

namespace A060418.P6548470178971176888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127354 (1 + n)) 10

end

end A060418.P6548470178971176888

/-! ## A060418.P17854826359577088830

`A028905(n+1)%A040020(n)`
-/

namespace A060418.P17854826359577088830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028905 (n + 1)) (A040020 n)

end

end A060418.P17854826359577088830

/-! ## A060418.P12318462939316492787

`A010879(A028905(n+1))`
-/

namespace A060418.P12318462939316492787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A028905 (n + 1)).toNat

end

end A060418.P12318462939316492787

/-! ## A060418.P16617084429683388811

`A047813(A357096(n+1))`
-/

namespace A060418.P16617084429683388811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 (A357096 (n + 1)).toNat

end

end A060418.P16617084429683388811

/-! ## A060418.P5605736788187865180

`A209928(p?[comp[n²]])`
-/

namespace A060418.P5605736788187865180
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209928 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A060418.P5605736788187865180

/-! ## A060418.P15455116201546997838

`A054055(Δ[A007504(n)])`
-/

namespace A060418.P15455116201546997838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 (f1 (n + 1) - f1 n).toNat

end

end A060418.P15455116201546997838

/-! ## A060418.P9632828128622338981

`A000030(A028906(n+1))`
-/

namespace A060418.P9632828128622338981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (A028906 (n + 1)).toNat

end

end A060418.P9632828128622338981

/-! ## A060418.P8929668403881931611

`A262401(A000040(2*n+1-n))`
-/

namespace A060418.P8929668403881931611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262401 (A000040 (2 * n + 1 - n)).toNat

end

end A060418.P8929668403881931611

/-! ## A060418.P13395056992667994421

`A262401(A101989(n+1))`
-/

namespace A060418.P13395056992667994421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262401 (A101989 (n + 1)).toNat

end

end A060418.P13395056992667994421

/-! ## A060418.P10856861215269436459

`A190599(A031216(n+1))`
-/

namespace A060418.P10856861215269436459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190599 (A031216 (n + 1)).toNat

end

end A060418.P10856861215269436459

/-! ## A060418.P12906994485674087360

`A190600(A031344(n+1))`
-/

namespace A060418.P12906994485674087360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190600 (A031344 (n + 1)).toNat

end

end A060418.P12906994485674087360

/-!
# A060419: a(n) = floor(3^log_2(n)).

The programs for A060419, the canonical program `A060419.P5533478609838020894` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060419 has offset 0).

The definition of A060419 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060419.P5533478609838020894

`floor(n^log2(3))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060419

/-- `floor(n^log2(3))` -/
def P5533478609838020894.Spec : Prop :=
  ∀ n, P5533478609838020894.a n = A060419 n

theorem P5533478609838020894.correct : P5533478609838020894.Spec := by
  intro n
  simp only [A060419]

end A060419

/-! ## A060419.P1123259130682112979

`fp[root(n+1, log2(3))]`
-/

namespace A060419.P1123259130682112979
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (1 / Real.logb 2 (3 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A060419.P1123259130682112979

namespace A060419

/-- `fp[root(n+1, log2(3))]` -/
def P1123259130682112979.Spec : Prop :=
  ∀ n, (P1123259130682112979.a n : ℤ) = A060419 n

end A060419

/-! ## A060419.P8420174180588360084

`A000196(ceil(n^log2(9)))`
-/

namespace A060419.P8420174180588360084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ⌈(n : ℝ) ^ (Real.logb 2 (9 : ℝ))⌉.toNat

end

end A060419.P8420174180588360084

namespace A060419

/-- `A000196(ceil(n^log2(9)))` -/
def P8420174180588360084.Spec : Prop :=
  ∀ n, P8420174180588360084.a n = A060419 n

end A060419

/-! ## A060419.P16554601472747491202

`A232424(n)-A001222(ceil(2^(n-1)))`
-/

namespace A060419.P16554601472747491202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232424 n - A001222 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat

end

end A060419.P16554601472747491202

namespace A060419

/-- `A232424(n)-A001222(ceil(2^(n-1)))` -/
def P16554601472747491202.Spec : Prop :=
  ∀ n, P16554601472747491202.a n = A060419 n

end A060419

/-! ## A060419.P9245391117752886972

`A232424(n)-A003313(A011782(n))`
-/

namespace A060419.P9245391117752886972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232424 n - A003313 (A011782 n).toNat

end

end A060419.P9245391117752886972

namespace A060419

/-- `A232424(n)-A003313(A011782(n))` -/
def P9245391117752886972.Spec : Prop :=
  ∀ n, P9245391117752886972.a n = A060419 n

end A060419

/-!
# A060420: Least decimal digit in n-th prime.

The programs for A060420, the canonical program `A060420.P6135912024622673130` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060420 has offset 1).

The definition of A060420 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060420.P12918037734414964198

`A028906(n+1)%10`
-/

namespace A060420.P12918037734414964198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028906 (n + 1)) 10

end

end A060420.P12918037734414964198

namespace A060420

/-- `A028906(n+1)%10` -/
def P12918037734414964198.Spec : Prop :=
  ∀ n, P12918037734414964198.a n = A060420 (n + 1)

end A060420

/-! ## A060420.P6135912024622673130

`val(∑{digits}[Δ[A007504(n)], 5^#], 5)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060420

/-- `val(∑{digits}[Δ[A007504(n)], 5^#], 5)` -/
def P6135912024622673130.Spec : Prop :=
  ∀ n, (P6135912024622673130.a n : ℤ) = A060420 (n + 1)

theorem P6135912024622673130.correct : P6135912024622673130.Spec := by
  intro n
  simp only [A060420, Nat.add_sub_cancel]

end A060420

/-! ## A060420.P117578234874506244

`val(∑{digits}[A000040(n+1), 5^#], 5)`
-/

namespace A060420.P117578234874506244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 5 ^ x).sum 5

end

end A060420.P117578234874506244

namespace A060420

/-- `val(∑{digits}[A000040(n+1), 5^#], 5)` -/
def P117578234874506244.Spec : Prop :=
  ∀ n, (P117578234874506244.a n : ℤ) = A060420 (n + 1)

end A060420

/-! ## A060420.P12649748470682496780

`A054054(A357096(n+1))`
-/

namespace A060420.P12649748470682496780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 (A357096 (n + 1)).toNat

end

end A060420.P12649748470682496780

namespace A060420

/-- `A054054(A357096(n+1))` -/
def P12649748470682496780.Spec : Prop :=
  ∀ n, P12649748470682496780.a n = A060420 (n + 1)

end A060420

/-! ## A060420.P3034893753057069053

`A054054(p?[comp[n²]])`
-/

namespace A060420.P3034893753057069053
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A060420.P3034893753057069053

namespace A060420

/-- `A054054(p?[comp[n²]])` -/
def P3034893753057069053.Spec : Prop :=
  ∀ n, P3034893753057069053.a n = A060420 (n + 1)

end A060420

/-! ## A060420.P18025607886166758426

`A010879(A028906(n+1))`
-/

namespace A060420.P18025607886166758426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A028906 (n + 1)).toNat

end

end A060420.P18025607886166758426

namespace A060420

/-- `A010879(A028906(n+1))` -/
def P18025607886166758426.Spec : Prop :=
  ∀ n, P18025607886166758426.a n = A060420 (n + 1)

end A060420

/-!
# A060421: Numbers k such that the first k digits of the decimal expansion of Pi form a prime.

The programs for A060421, there is no canonical definition to state claims against.
-/

/-! ## A060421.P7194649165555944667

`A094875(n+1)+1`
-/

namespace A060421.P7194649165555944667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094875 (n + 1) + 1

end

end A060421.P7194649165555944667

/-! ## A060421.P10445837360431787265

`A140515(A231336(n+1)+1)+1`
-/

namespace A060421.P10445837360431787265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140515 (A231336 (n + 1) + 1).toNat + 1

end

end A060421.P10445837360431787265

/-!
# A060422: Number of acute triangles made from vertices of a regular n-gon.

The programs for A060422, the canonical program `A060422.P12629638885241227031` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060422 has offset 0).

The definition of A060422 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060422.P12629638885241227031

`ogf((x^3-x^4+2x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060422

/-- `ogf((x^3-x^4+2x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P12629638885241227031.Spec : Prop :=
  ∀ n, P12629638885241227031.a n = A060422 n

theorem P12629638885241227031.correct : P12629638885241227031.Spec := by
  intro n
  simp only [A060422]

end A060422

/-! ## A060422.P9566130866723270710

`n*(2*n²-6*n+7-3*(2*n-3)*(-1)^n)/48`
-/

namespace A060422.P9566130866723270710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((2 * n ^ 2 : ℤ) - (6 * n : ℤ) + 7 - 3 * ((2 * n : ℤ) - 3) * (-1) ^ n) : ℚ) / 48

end

end A060422.P9566130866723270710

namespace A060422

/-- `n*(2*n²-6*n+7-3*(2*n-3)*(-1)^n)/48` -/
def P9566130866723270710.Spec : Prop :=
  ∀ n, P9566130866723270710.a n = (A060422 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9566130866723270710.correct : P9566130866723270710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060422, Nat.add_sub_cancel, A060422.P9566130866723270710.a, A060422.P12629638885241227031.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060422

/-! ## A060422.P9160012023522996021

`∑[A245288(or(1, n))]-A245288(n)`
-/

namespace A060422.P9160012023522996021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A245288 n

end

end A060422.P9160012023522996021

namespace A060422

/-- `∑[A245288(or(1, n))]-A245288(n)` -/
def P9160012023522996021.Spec : Prop :=
  ∀ n, P9160012023522996021.a n = A060422 n

end A060422

/-! ## A060422.P9902090706688718770

`∑[A142150(n)²]-A000326(A142150(n))`
-/

namespace A060422.P9902090706688718770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000326 (A142150 n).toNat

end

end A060422.P9902090706688718770

namespace A060422

/-- `∑[A142150(n)²]-A000326(A142150(n))` -/
def P9902090706688718770.Spec : Prop :=
  ∀ n, P9902090706688718770.a n = A060422 n

end A060422

/-! ## A060422.P17779129631898584412

`∑[∑[n]]-n*∑[A057979(n+1)]`
-/

namespace A060422.P17779129631898584412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A060422.P17779129631898584412

namespace A060422

/-- `∑[∑[n]]-n*∑[A057979(n+1)]` -/
def P17779129631898584412.Spec : Prop :=
  ∀ n, P17779129631898584412.a n = A060422 n

end A060422

/-! ## A060422.P77887237690230896

`∑{#}[n-1, C(#, 2)-C(floor(n/2), 2)]`
-/

namespace A060422.P77887237690230896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((Nat.choose k 2 : ℤ) - (Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2 : ℤ))

end

end A060422.P77887237690230896

namespace A060422

/-- `∑{#}[n-1, C(#, 2)-C(floor(n/2), 2)]` -/
def P77887237690230896.Spec : Prop :=
  ∀ n, P77887237690230896.a n = A060422 n

end A060422

/-! ## A060422.P1273677489765782077

`∑[∑[n]]-n*eq[1, A007318(n)]`
-/

namespace A060422.P1273677489765782077
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n * SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n : ℤ)

end

end A060422.P1273677489765782077

namespace A060422

/-- `∑[∑[n]]-n*eq[1, A007318(n)]` -/
def P1273677489765782077.Spec : Prop :=
  ∀ n, P1273677489765782077.a n = A060422 n

end A060422

/-! ## A060422.P7880167116501444412

`∑[∑[n]]-n*eq[1, A131063(n)]`
-/

namespace A060422.P7880167116501444412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n * SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n : ℤ)

end

end A060422.P7880167116501444412

namespace A060422

/-- `∑[∑[n]]-n*eq[1, A131063(n)]` -/
def P7880167116501444412.Spec : Prop :=
  ∀ n, P7880167116501444412.a n = A060422 n

end A060422

/-! ## A060422.P2255992381002941622

`∑[∑[n]]-n*eq[1, A008292(n+1)]`
-/

namespace A060422.P2255992381002941622
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n * SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n : ℤ)

end

end A060422.P2255992381002941622

namespace A060422

/-- `∑[∑[n]]-n*eq[1, A008292(n+1)]` -/
def P2255992381002941622.Spec : Prop :=
  ∀ n, P2255992381002941622.a n = A060422 n

end A060422

/-!
# A060423: Number of obtuse triangles made from vertices of a regular n-gon.

The programs for A060423, the canonical program `A060423.P6661555164251420653` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060423 has offset 0).

The definition of A060423 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060423.P6661555164251420653

`ogf((5x^5+x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060423

/-- `ogf((5x^5+x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P6661555164251420653.Spec : Prop :=
  ∀ n, P6661555164251420653.a n = A060423 n

theorem P6661555164251420653.correct : P6661555164251420653.Spec := by
  intro n
  simp only [A060423]

end A060423

/-! ## A060423.P10093604673777187994

`n*(2*n-3-(-1)^n)*(2*n-7-(-1)^n)/32`
-/

namespace A060423.P10093604673777187994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((2 * n : ℤ) - 3 - (-1) ^ n) * ((2 * n : ℤ) - 7 - (-1) ^ n) : ℚ) / 32

end

end A060423.P10093604673777187994

namespace A060423

/-- `n*(2*n-3-(-1)^n)*(2*n-7-(-1)^n)/32` -/
def P10093604673777187994.Spec : Prop :=
  ∀ n, P10093604673777187994.a n = (A060423 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10093604673777187994.correct : P10093604673777187994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060423, Nat.add_sub_cancel, A060423.P10093604673777187994.a, A060423.P6661555164251420653.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060423

/-! ## A060423.P16144072841006294074

`C(abs(floor((n-1)/2)), 2)*n`
-/

namespace A060423.P16144072841006294074
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |⌊((n : ℤ) - 1 : ℚ) / 2⌋|.toNat 2 * n

end

end A060423.P16144072841006294074

namespace A060423

/-- `C(abs(floor((n-1)/2)), 2)*n` -/
def P16144072841006294074.Spec : Prop :=
  ∀ n, (P16144072841006294074.a n : ℤ) = A060423 n

end A060423

/-! ## A060423.P880477785961626576

`n*C(∑[char[2*n+3]], 2)`
-/

namespace A060423.P880477785961626576
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A060423.P880477785961626576

namespace A060423

/-- `n*C(∑[char[2*n+3]], 2)` -/
def P880477785961626576.Spec : Prop :=
  ∀ n, (P880477785961626576.a n : ℤ) = A060423 n

end A060423

/-! ## A060423.P13616571620666205229

`∑[a(n-2)+val(∑[n], n)]*n` with `a(0)=1, a(1)=-1, a(2)=0`
-/

namespace A060423.P13616571620666205229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0] fun n f1 =>
  f1 (n - 2) + (SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f2 j) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n : ℤ)

end

end A060423.P13616571620666205229

namespace A060423

/-- `∑[a(n-2)+val(∑[n], n)]*n` -/
def P13616571620666205229.Spec : Prop :=
  ∀ n, P13616571620666205229.a n = A060423 n

end A060423

/-! ## A060423.P14517648134831963880

`n*(∑[A057979(n)]-n)`
-/

namespace A060423.P14517648134831963880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))

end

end A060423.P14517648134831963880

namespace A060423

/-- `n*(∑[A057979(n)]-n)` -/
def P14517648134831963880.Spec : Prop :=
  ∀ n, P14517648134831963880.a n = A060423 n

end A060423

/-! ## A060423.P3825866879572989702

`n*A161680(A140106(n+1))`
-/

namespace A060423.P3825866879572989702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A161680 (A140106 (n + 1)).toNat

end

end A060423.P3825866879572989702

namespace A060423

/-- `n*A161680(A140106(n+1))` -/
def P3825866879572989702.Spec : Prop :=
  ∀ n, P3825866879572989702.a n = A060423 n

end A060423

/-! ## A060423.P11080287893398236066

`n*(A152947(A065033(n))-1)`
-/

namespace A060423.P11080287893398236066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A152947 (A065033 n).toNat - 1)

end

end A060423.P11080287893398236066

namespace A060423

/-- `n*(A152947(A065033(n))-1)` -/
def P11080287893398236066.Spec : Prop :=
  ∀ n, P11080287893398236066.a n = A060423 n

end A060423

/-! ## A060423.P7762222977299188096

`n*A161680(A065033(n)-1)`
-/

namespace A060423.P7762222977299188096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A161680 (A065033 n - 1).toNat

end

end A060423.P7762222977299188096

namespace A060423

/-- `n*A161680(A065033(n)-1)` -/
def P7762222977299188096.Spec : Prop :=
  ∀ n, P7762222977299188096.a n = A060423 n

end A060423

/-! ## A060423.P5786906324251616388

`n*(A055802(n+3)-n)`
-/

namespace A060423.P5786906324251616388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A055802 (n + 3) - (n : ℤ))

end

end A060423.P5786906324251616388

namespace A060423

/-- `n*(A055802(n+3)-n)` -/
def P5786906324251616388.Spec : Prop :=
  ∀ n, P5786906324251616388.a n = A060423 n

end A060423

/-! ## A060423.P11799518975065531951

`n*(A114220(n+2)-n)`
-/

namespace A060423.P11799518975065531951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A114220 (n + 2) - (n : ℤ))

end

end A060423.P11799518975065531951

namespace A060423

/-- `n*(A114220(n+2)-n)` -/
def P11799518975065531951.Spec : Prop :=
  ∀ n, P11799518975065531951.a n = A060423 n

end A060423

/-! ## A060423.P13495688407366167453

`∑{#}[floor((n-1)/2)-1, n*#]`
-/

namespace A060423.P13495688407366167453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * k

end

end A060423.P13495688407366167453

namespace A060423

/-- `∑{#}[floor((n-1)/2)-1, n*#]` -/
def P13495688407366167453.Spec : Prop :=
  ∀ n, (P13495688407366167453.a n : ℤ) = A060423 n

end A060423

/-! ## A060423.P9639844695002989880

`n*(record[A285732(n+1)]-n)`
-/

namespace A060423.P9639844695002989880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ))

end

end A060423.P9639844695002989880

namespace A060423

/-- `n*(record[A285732(n+1)]-n)` -/
def P9639844695002989880.Spec : Prop :=
  ∀ n, P9639844695002989880.a n = A060423 n

end A060423

/-! ## A060423.P1524255650273709106

`n*A083920(C(ceil(n/2), 2))`
-/

namespace A060423.P1524255650273709106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A083920 (Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2)

end

end A060423.P1524255650273709106

namespace A060423

/-- `n*A083920(C(ceil(n/2), 2))` -/
def P1524255650273709106.Spec : Prop :=
  ∀ n, P1524255650273709106.a n = A060423 n

end A060423

/-! ## A060423.P2739079491899065877

`n*A002265(A325688(n))`
-/

namespace A060423.P2739079491899065877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A002265 (A325688 n).toNat

end

end A060423.P2739079491899065877

namespace A060423

/-- `n*A002265(A325688(n))` -/
def P2739079491899065877.Spec : Prop :=
  ∀ n, P2739079491899065877.a n = A060423 n

end A060423

/-!
# A060424: Record-setting n's for the function q(n), the minimum prime q such that n(q+1)-1 is prime p (i.e., q(n) > q(j) for all 0 < j < n).

The programs for A060424, there is no canonical definition to state claims against.
-/

/-! ## A060424.P1052464760065566364

`round(A062256(n+1)/A000203(A062252(n+1)))`
-/

namespace A060424.P1052464760065566364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A062256 (n + 1) : ℚ) / (A000203 (A062252 (n + 1)).toNat : ℚ))

end

end A060424.P1052464760065566364

/-! ## A060424.P4741476615407939638

`A368100(A047141(n))`
-/

namespace A060424.P4741476615407939638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368100 (A047141 n).toNat

end

end A060424.P4741476615407939638

/-! ## A060424.P10028090117235757361

`A377028(A366608(n))`
-/

namespace A060424.P10028090117235757361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377028 (A366608 n).toNat

end

end A060424.P10028090117235757361

/-!
# A060425: Primes of form n*4^n - 1.

The programs for A060425, there is no canonical definition to state claims against.
-/

/-! ## A060425.P2618572345002496501

`A060416(A086661(n+1))`
-/

namespace A060425.P2618572345002496501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060416 (A086661 (n + 1)).toNat

end

end A060425.P2618572345002496501

/-! ## A060425.P421363678510411751

`A018215(A086661(n+1))-abs(A158388(n))`
-/

namespace A060425.P421363678510411751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018215 (A086661 (n + 1)).toNat - |A158388 n|

end

end A060425.P421363678510411751

/-! ## A060425.P13728686522275475447

`A018215(A086661(n+1))-abs(A165326(n))`
-/

namespace A060425.P13728686522275475447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018215 (A086661 (n + 1)).toNat - |A165326 n|

end

end A060425.P13728686522275475447

/-! ## A060425.P10179200472925256618

`A018215(A086661(n+1))-A225800(n+1)`
-/

namespace A060425.P10179200472925256618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018215 (A086661 (n + 1)).toNat - A225800 (n + 1)

end

end A060425.P10179200472925256618

/-! ## A060425.P8279487296818423460

`A018215(A086661(n+1))-abs(A153881(n+1))`
-/

namespace A060425.P8279487296818423460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018215 (A086661 (n + 1)).toNat - |A153881 (n + 1)|

end

end A060425.P8279487296818423460

/-!
# A060426: a(n) is the number of degrees in the sequence of the degrees of the irreducible representations of the symmetric group S_n that appear only once.

The programs for A060426, there is no canonical definition to state claims against.
-/

/-! ## A060426.P11186843134563687228

`A060437(1+n)-A318558(n+1)`
-/

namespace A060426.P11186843134563687228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060437 (1 + n) - A318558 (n + 1)

end

end A060426.P11186843134563687228

/-! ## A060426.P5052496254534877126

`A069010(xor(∑[n], A036378(n)))`
-/

namespace A060426.P5052496254534877126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (Int.xor ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A036378 n)).toNat

end

end A060426.P5052496254534877126

/-! ## A060426.P5565382036918487005

`A087116(lcm(A034839(n), A181716(n)))`
-/

namespace A060426.P5565382036918487005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 (Int.lcm (A034839 n) (A181716 n))

end

end A060426.P5565382036918487005

/-! ## A060426.P135758234071585341

`A000700(A194276(n)+A123508(n+3))`
-/

namespace A060426.P135758234071585341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (A194276 n + A123508 (n + 3)).toNat

end

end A060426.P135758234071585341

/-! ## A060426.P1798813796849803555

`∑{e}[(T(n-1,k)+T(n-1,k-1))², A000010(#)]` with `a(0)=3, a(1)=1, a(2)=-3, a(3)=2`
-/

namespace A060426.P1798813796849803555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, -3, 2] fun n f1 =>
  (SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000010 (Nat.factorization (f1 n).natAbs p)

end

end A060426.P1798813796849803555

/-!
# A060429: a(n) = 4*prime(n)^2+1.

The programs for A060429, the canonical program `A060429.P17554722288178337545` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060429 has offset 1).

The definition of A060429 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*A000040(n+1)²+1` (program `A060429.P17554722288178337545`, by `A060429.P17554722288178337545.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060429.P17531702855464444184

`4*A001248(n+1)+1`
-/

namespace A060429.P17531702855464444184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001248 (n + 1) + 1

end

end A060429.P17531702855464444184

namespace A060429

/-- `4*A001248(n+1)+1` -/
def P17531702855464444184.Spec : Prop :=
  ∀ n, P17531702855464444184.a n = A060429 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17531702855464444184.correct : P17531702855464444184.Spec := by
  sequence_tactic Tactics.offset_window_closers [A060429] [A060429.P17531702855464444184.a, A060429.P17554722288178337545.a] []

end A060429

/-! ## A060429.P17554722288178337545

`4*A000040(n+1)²+1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060429

/-- `4*A000040(n+1)²+1` -/
def P17554722288178337545.Spec : Prop :=
  ∀ n, P17554722288178337545.a n = A060429 (n + 1)

theorem P17554722288178337545.correct : P17554722288178337545.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel]

end A060429

/-! ## A060429.P3731160348963227952

`1+A069262(1+n)`
-/

namespace A060429.P3731160348963227952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A069262 (1 + n)

end

end A060429.P3731160348963227952

namespace A060429

/-- `1+A069262(1+n)` -/
def P3731160348963227952.Spec : Prop :=
  ∀ n, P3731160348963227952.a n = A060429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3731160348963227952.correct : P3731160348963227952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060429] [A060429.P3731160348963227952.a, A060429.P17554722288178337545.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a]

end A060429

/-! ## A060429.P761452092633980338

`1+A100484(1+n)²`
-/

namespace A060429.P761452092633980338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A100484 (1 + n) ^ 2

end

end A060429.P761452092633980338

namespace A060429

/-- `1+A100484(1+n)²` -/
def P761452092633980338.Spec : Prop :=
  ∀ n, P761452092633980338.a n = A060429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P761452092633980338.correct : P761452092633980338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060429] [A060429.P761452092633980338.a, A060429.P17554722288178337545.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a]

end A060429

/-! ## A060429.P7808546899549498255

`2*A079704(n+1)+1`
-/

namespace A060429.P7808546899549498255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A079704 (n + 1) + 1

end

end A060429.P7808546899549498255

namespace A060429

/-- `2*A079704(n+1)+1` -/
def P7808546899549498255.Spec : Prop :=
  ∀ n, P7808546899549498255.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7808546899549498255.correct : P7808546899549498255.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P7808546899549498255.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A079704, A079704.P2518524558801344655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P2852970391413514737

`2*A179262(n+1)+3`
-/

namespace A060429.P2852970391413514737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179262 (n + 1) + 3

end

end A060429.P2852970391413514737

namespace A060429

/-- `2*A179262(n+1)+3` -/
def P2852970391413514737.Spec : Prop :=
  ∀ n, P2852970391413514737.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2852970391413514737.correct : P2852970391413514737.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P2852970391413514737.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A179262, A179262.P11823652442846910111.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P5121502288805594742

`4*A066872(n+1)-3`
-/

namespace A060429.P5121502288805594742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A066872 (n + 1) - 3

end

end A060429.P5121502288805594742

namespace A060429

/-- `4*A066872(n+1)-3` -/
def P5121502288805594742.Spec : Prop :=
  ∀ n, P5121502288805594742.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5121502288805594742.correct : P5121502288805594742.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P5121502288805594742.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A066872, A066872.P16166098773502812344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P7156930590917111005

`4*A084920(n+1)+5`
-/

namespace A060429.P7156930590917111005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A084920 (n + 1) + 5

end

end A060429.P7156930590917111005

namespace A060429

/-- `4*A084920(n+1)+5` -/
def P7156930590917111005.Spec : Prop :=
  ∀ n, P7156930590917111005.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7156930590917111005.correct : P7156930590917111005.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P7156930590917111005.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A084920, A084920.P13392903182497119137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P2764794932180841287

`(A037168(n+1)+2)²+1`
-/

namespace A060429.P2764794932180841287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A037168 (n + 1) + 2) ^ 2 + 1

end

end A060429.P2764794932180841287

namespace A060429

/-- `(A037168(n+1)+2)²+1` -/
def P2764794932180841287.Spec : Prop :=
  ∀ n, P2764794932180841287.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2764794932180841287.correct : P2764794932180841287.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P2764794932180841287.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037168, A037168.P225285487484933431.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P17909984377741967270

`(1-A072055(n+1))²+1`
-/

namespace A060429.P17909984377741967270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A072055 (n + 1)) ^ 2 + 1

end

end A060429.P17909984377741967270

namespace A060429

/-- `(1-A072055(n+1))²+1` -/
def P17909984377741967270.Spec : Prop :=
  ∀ n, P17909984377741967270.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17909984377741967270.correct : P17909984377741967270.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P17909984377741967270.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P6611194338928929380

`(2-A089241(n+1))²+1`
-/

namespace A060429.P6611194338928929380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A089241 (n + 1)) ^ 2 + 1

end

end A060429.P6611194338928929380

namespace A060429

/-- `(2-A089241(n+1))²+1` -/
def P6611194338928929380.Spec : Prop :=
  ∀ n, P6611194338928929380.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6611194338928929380.correct : P6611194338928929380.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P6611194338928929380.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P8545730004303322522

`(A001749(n+1)/2)²+1`
-/

namespace A060429.P8545730004303322522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001749 (n + 1) : ℚ) / 2) ^ 2 + 1

end

end A060429.P8545730004303322522

namespace A060429

/-- `(A001749(n+1)/2)²+1` -/
def P8545730004303322522.Spec : Prop :=
  ∀ n, P8545730004303322522.a n = (A060429 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8545730004303322522.correct : P8545730004303322522.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P8545730004303322522.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P7199489073927606605

`A079705(n+1)+A066872(n+1)`
-/

namespace A060429.P7199489073927606605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079705 (n + 1) + A066872 (n + 1)

end

end A060429.P7199489073927606605

namespace A060429

/-- `A079705(n+1)+A066872(n+1)` -/
def P7199489073927606605.Spec : Prop :=
  ∀ n, P7199489073927606605.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7199489073927606605.correct : P7199489073927606605.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P7199489073927606605.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A066872, A066872.P16166098773502812344.a, A079705, A079705.P5346247359754052354.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P4847197876892736497

`A267144(n+1)+A110833(n+1)`
-/

namespace A060429.P4847197876892736497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267144 (n + 1) + A110833 (n + 1)

end

end A060429.P4847197876892736497

namespace A060429

/-- `A267144(n+1)+A110833(n+1)` -/
def P4847197876892736497.Spec : Prop :=
  ∀ n, P4847197876892736497.a n = A060429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4847197876892736497.correct : P4847197876892736497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060429] [A060429.P4847197876892736497.a, A060429.P17554722288178337545.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A110833, A110833.P2318291333998140493.a, A267144, A267144.P16510657683815295351.a, A000567, A000567.P17850767079432249295.a]

end A060429

/-! ## A060429.P11785512647765617334

`A000040(n+1)*A001749(n+1)+1`
-/

namespace A060429.P11785512647765617334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A001749 (n + 1) + 1

end

end A060429.P11785512647765617334

namespace A060429

/-- `A000040(n+1)*A001749(n+1)+1` -/
def P11785512647765617334.Spec : Prop :=
  ∀ n, P11785512647765617334.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11785512647765617334.correct : P11785512647765617334.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P11785512647765617334.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P3429366883889220654

`(A000040(n+1)-A001748(n+1))²+1`
-/

namespace A060429.P3429366883889220654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) - A001748 (n + 1)) ^ 2 + 1

end

end A060429.P3429366883889220654

namespace A060429

/-- `(A000040(n+1)-A001748(n+1))²+1` -/
def P3429366883889220654.Spec : Prop :=
  ∀ n, P3429366883889220654.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3429366883889220654.correct : P3429366883889220654.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P3429366883889220654.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P5471826862251084062

`A066872(n+1)+A000040(n+1)*A001748(n+1)`
-/

namespace A060429.P5471826862251084062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 1) + A000040 (n + 1) * A001748 (n + 1)

end

end A060429.P5471826862251084062

namespace A060429

/-- `A066872(n+1)+A000040(n+1)*A001748(n+1)` -/
def P5471826862251084062.Spec : Prop :=
  ∀ n, P5471826862251084062.a n = A060429 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5471826862251084062.correct : P5471826862251084062.Spec := by
  intro n
  simp only [A060429, Nat.add_sub_cancel, A060429.P5471826862251084062.a, A060429.P17554722288178337545.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A066872, A066872.P16166098773502812344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060429

/-! ## A060429.P18305071289744312003

`(A138454(n+1)+A138422(n+1))/A138422(n+1)`
-/

namespace A060429.P18305071289744312003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138454 (n + 1) + A138422 (n + 1) : ℚ) / (A138422 (n + 1) : ℚ)

end

end A060429.P18305071289744312003

namespace A060429

/-- `(A138454(n+1)+A138422(n+1))/A138422(n+1)` -/
def P18305071289744312003.Spec : Prop :=
  ∀ n, P18305071289744312003.a n = (A060429 (n + 1) : ℚ)

end A060429

/-! ## A060429.P16022825023501257241

`1+A001747(n+2)²`
-/

namespace A060429.P16022825023501257241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001747 (n + 2) ^ 2

end

end A060429.P16022825023501257241

namespace A060429

/-- `1+A001747(n+2)²` -/
def P16022825023501257241.Spec : Prop :=
  ∀ n, P16022825023501257241.a n = A060429 (n + 1)

end A060429

/-! ## A060429.P2005818712156344688

`A053755(A000040(n+1))`
-/

namespace A060429.P2005818712156344688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 (A000040 (n + 1)).toNat

end

end A060429.P2005818712156344688

namespace A060429

/-- `A053755(A000040(n+1))` -/
def P2005818712156344688.Spec : Prop :=
  ∀ n, P2005818712156344688.a n = A060429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2005818712156344688.correct : P2005818712156344688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060429] [A060429.P2005818712156344688.a, A060429.P17554722288178337545.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A053755, A053755.P11748163540145338459.a]

end A060429

/-!
# A060430: Residue C(2^n,n) mod C(2^n,2).

The programs for A060430, the canonical program `A060430.P14763598184096158402` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060430 has offset 1).

The definition of A060430 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2^(n+1), n+1)%C(2^(n+1), 2)` (program `A060430.P14763598184096158402`, by `A060430.P14763598184096158402.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060430.P14763598184096158402

`C(2^(n+1), n+1)%C(2^(n+1), 2)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060430

/-- `C(2^(n+1), n+1)%C(2^(n+1), 2)` -/
def P14763598184096158402.Spec : Prop :=
  ∀ n, (P14763598184096158402.a n : ℤ) = A060430 (n + 1)

theorem P14763598184096158402.correct : P14763598184096158402.Spec := by
  intro n
  simp only [A060430, Nat.add_sub_cancel]

end A060430

/-! ## A060430.P13137109206853120008

`A014070(n+1)%A006516(n+1)`
-/

namespace A060430.P13137109206853120008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014070 (n + 1)) (A006516 (n + 1))

end

end A060430.P13137109206853120008

namespace A060430

/-- `A014070(n+1)%A006516(n+1)` -/
def P13137109206853120008.Spec : Prop :=
  ∀ n, P13137109206853120008.a n = A060430 (n + 1)

end A060430

/-!
# A060431: Number of cubefree numbers <= n.

The programs for A060431, the canonical program `A060431.P11440312410664627768` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060431 has offset 1).

The definition of A060431 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060431.P11440312410664627768

`∑[∏{e}[1+n, round(1/#)]]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060431

/-- `∑[∏{e}[1+n, round(1/#)]]` -/
def P11440312410664627768.Spec : Prop :=
  ∀ n, P11440312410664627768.a n = A060431 (n + 1)

theorem P11440312410664627768.correct : P11440312410664627768.Spec := by
  intro n
  simp only [A060431, Nat.add_sub_cancel]

end A060431

/-! ## A060431.P11674343176621038441

`∑[∏{e}[n+1, #!]²%3]`
-/

namespace A060431.P11674343176621038441
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p)) ^ 2 % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P11674343176621038441

namespace A060431

/-- `∑[∏{e}[n+1, #!]²%3]` -/
def P11674343176621038441.Spec : Prop :=
  ∀ n, (P11674343176621038441.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P2237101222479102353

`∑[floor(∏{e}[n+1, #/#!])]`
-/

namespace A060431.P2237101222479102353
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p : ℚ) / (Nat.factorial (Nat.factorization (f2 n) p) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P2237101222479102353

namespace A060431

/-- `∑[floor(∏{e}[n+1, #/#!])]` -/
def P2237101222479102353.Spec : Prop :=
  ∀ n, P2237101222479102353.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P4072066724787614087

`∑[∏{e}[n+1, C(C(3, #), 3)]²]`
-/

namespace A060431.P4072066724787614087
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (Nat.choose 3 (Nat.factorization (f2 n) p)) 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P4072066724787614087

namespace A060431

/-- `∑[∏{e}[n+1, C(C(3, #), 3)]²]` -/
def P4072066724787614087.Spec : Prop :=
  ∀ n, (P4072066724787614087.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P11909483805730217714

`∑[C(2, ∑{e}[n+1, #!-#])]`
-/

namespace A060431.P11909483805730217714
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f2 n), ((Nat.factorial (Nat.factorization (f2 n) p) : ℤ) - (Nat.factorization (f2 n) p : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P11909483805730217714

namespace A060431

/-- `∑[C(2, ∑{e}[n+1, #!-#])]` -/
def P11909483805730217714.Spec : Prop :=
  ∀ n, (P11909483805730217714.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P51855573865533661

`∑[C(∑{e}[n+1, #], ∑{e}[n+1, #!])]`
-/

namespace A060431.P51855573865533661
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorial (Nat.factorization (f3 n) p))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P51855573865533661

namespace A060431

/-- `∑[C(∑{e}[n+1, #], ∑{e}[n+1, #!])]` -/
def P51855573865533661.Spec : Prop :=
  ∀ n, (P51855573865533661.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P10470977666509829096

`∏{e}[1+n, round(1/#)]+a(n-1)` with `a(0)=1`
-/

namespace A060431.P10470977666509829096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f1 n) p : ℚ)) + a (n - 1)

end

end A060431.P10470977666509829096

namespace A060431

/-- `∏{e}[1+n, round(1/#)]+a(n-1)` -/
def P10470977666509829096.Spec : Prop :=
  ∀ n, P10470977666509829096.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P368327119308060688

`∑[C(∏{p}[1+n, gcd(n+1, #²)], n+1)]`
-/

namespace A060431.P368327119308060688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∏ p ∈ Nat.primeFactors (f2 n), Nat.gcd (n + 1) (p ^ 2)) (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P368327119308060688

namespace A060431

/-- `∑[C(∏{p}[1+n, gcd(n+1, #²)], n+1)]` -/
def P368327119308060688.Spec : Prop :=
  ∀ n, (P368327119308060688.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P5427495825532840928

`∑[C(∏{e}[n+1, (#+1)%2+1], ∏{e}[n+1, #])]`
-/

namespace A060431.P5427495825532840928
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∏ p ∈ Nat.primeFactors (f2 n), ((Nat.factorization (f2 n) p + 1) % 2 + 1)) (∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P5427495825532840928

namespace A060431

/-- `∑[C(∏{e}[n+1, (#+1)%2+1], ∏{e}[n+1, #])]` -/
def P5427495825532840928.Spec : Prop :=
  ∀ n, (P5427495825532840928.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P5596578294739157478

`∑[A212793(1+n)]`
-/

namespace A060431.P5596578294739157478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212793 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P5596578294739157478

namespace A060431

/-- `∑[A212793(1+n)]` -/
def P5596578294739157478.Spec : Prop :=
  ∀ n, P5596578294739157478.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P4866697186255598847

`∑[abs(A053864(n+1))]`
-/

namespace A060431.P4866697186255598847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A053864 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P4866697186255598847

namespace A060431

/-- `∑[abs(A053864(n+1))]` -/
def P4866697186255598847.Spec : Prop :=
  ∀ n, P4866697186255598847.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P3814755305981464442

`∑[abs(A189021(n+1))]`
-/

namespace A060431.P3814755305981464442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A189021 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P3814755305981464442

namespace A060431

/-- `∑[abs(A189021(n+1))]` -/
def P3814755305981464442.Spec : Prop :=
  ∀ n, P3814755305981464442.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P7708607189186018776

`∑[abs(A363551(n+1))]`
-/

namespace A060431.P7708607189186018776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A363551 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P7708607189186018776

namespace A060431

/-- `∑[abs(A363551(n+1))]` -/
def P7708607189186018776.Spec : Prop :=
  ∀ n, P7708607189186018776.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P4509428205712413815

`∑[A072911(n+1)%2]`
-/

namespace A060431.P4509428205712413815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072911 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P4509428205712413815

namespace A060431

/-- `∑[A072911(n+1)%2]` -/
def P4509428205712413815.Spec : Prop :=
  ∀ n, P4509428205712413815.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P6224038782943641021

`∑[and(1, A307428(n+1))]`
-/

namespace A060431.P6224038782943641021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A307428 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P6224038782943641021

namespace A060431

/-- `∑[and(1, A307428(n+1))]` -/
def P6224038782943641021.Spec : Prop :=
  ∀ n, P6224038782943641021.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P7400411298648692584

`fp[A004709(n+1)-1]`
-/

namespace A060431.P7400411298648692584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A060431.P7400411298648692584

namespace A060431

/-- `fp[A004709(n+1)-1]` -/
def P7400411298648692584.Spec : Prop :=
  ∀ n, (P7400411298648692584.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P16249136966433207248

`∑[round(acot(A317941(n+1)))]`
-/

namespace A060431.P16249136966433207248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A317941 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P16249136966433207248

namespace A060431

/-- `∑[round(acot(A317941(n+1)))]` -/
def P16249136966433207248.Spec : Prop :=
  ∀ n, P16249136966433207248.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P6680261124480235434

`∑[floor(1/A008834(n+1))]`
-/

namespace A060431.P6680261124480235434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A008834 (n + 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060431.P6680261124480235434

namespace A060431

/-- `∑[floor(1/A008834(n+1))]` -/
def P6680261124480235434.Spec : Prop :=
  ∀ n, P6680261124480235434.a n = A060431 (n + 1)

end A060431

/-! ## A060431.P4577657757905376429

`∑[char[lt[A051903(n+2), 3]+1]]+1`
-/

namespace A060431.P4577657757905376429
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 2)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A060431.P4577657757905376429

namespace A060431

/-- `∑[char[lt[A051903(n+2), 3]+1]]+1` -/
def P4577657757905376429.Spec : Prop :=
  ∀ n, (P4577657757905376429.a n : ℤ) = A060431 (n + 1)

end A060431

/-! ## A060431.P10293753725083395023

`1-∑[char[lt[0, A056626(n+1)]]]+n`
-/

namespace A060431.P10293753725083395023
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056626 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (n : ℤ)

end

end A060431.P10293753725083395023

namespace A060431

/-- `1-∑[char[lt[0, A056626(n+1)]]]+n` -/
def P10293753725083395023.Spec : Prop :=
  ∀ n, P10293753725083395023.a n = A060431 (n + 1)

end A060431

/-!
# A060432: Partial sums of A002024.

The programs for A060432, the canonical program `A060432.P9064666053418794146` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060432 has offset 1).

The definition of A060432 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060432.P9064666053418794146

`A000330(A003056(n+1))+(A003056(n+1)+1)*(n+1-A057944(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060432

/-- `A000330(A003056(n+1))+(A003056(n+1)+1)*(n+1-A057944(n+1))` -/
def P9064666053418794146.Spec : Prop :=
  ∀ n, P9064666053418794146.a n = A060432 (n + 1)

theorem P9064666053418794146.correct : P9064666053418794146.Spec := by
  intro n
  simp only [A060432, Nat.add_sub_cancel]

end A060432

/-! ## A060432.P3523478388523668304

`∑[fp[∑[n]]]`
-/

namespace A060432.P3523478388523668304
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060432.P3523478388523668304

namespace A060432

/-- `∑[fp[∑[n]]]` -/
def P3523478388523668304.Spec : Prop :=
  ∀ n, (P3523478388523668304.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P11482591364994226066

`∑[∑[char[∑[n]]]]`
-/

namespace A060432.P11482591364994226066
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060432.P11482591364994226066

namespace A060432

/-- `∑[∑[char[∑[n]]]]` -/
def P11482591364994226066.Spec : Prop :=
  ∀ n, (P11482591364994226066.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P3088989629868760316

`abs(∑[∑[T(n-1,k)²]])` with `a(0)=1`
-/

namespace A060432.P3088989629868760316
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060432.P3088989629868760316

namespace A060432

/-- `abs(∑[∑[T(n-1,k)²]])` -/
def P3088989629868760316.Spec : Prop :=
  ∀ n, (P3088989629868760316.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P6530782054225475707

`abs(∑[∑[sqrt(T(n-1,k))]])` with `a(0)=1`
-/

namespace A060432.P6530782054225475707
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f2 =>
  Real.sqrt (SequenceMachineLib.triUp f2 n)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A060432.P6530782054225475707

namespace A060432

/-- `abs(∑[∑[sqrt(T(n-1,k))]])` -/
def P6530782054225475707.Spec : Prop :=
  ∀ n, P6530782054225475707.a n = (A060432 (n + 1) : ℝ)

end A060432

/-! ## A060432.P10846688604829558186

`ceil(∑[∑[abs(T(n-1,k))]])` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A060432.P10846688604829558186
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060432.P10846688604829558186

namespace A060432

/-- `ceil(∑[∑[abs(T(n-1,k))]])` -/
def P10846688604829558186.Spec : Prop :=
  ∀ n, (P10846688604829558186.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P15429315251914983250

`floor(∑[∑[T(n-1,k)²]])` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A060432.P15429315251914983250
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060432.P15429315251914983250

namespace A060432

/-- `floor(∑[∑[T(n-1,k)²]])` -/
def P15429315251914983250.Spec : Prop :=
  ∀ n, (P15429315251914983250.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P3123399910908018558

`1+∑[row(n)]+n`
-/

namespace A060432.P3123399910908018558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A060432.P3123399910908018558

namespace A060432

/-- `1+∑[row(n)]+n` -/
def P3123399910908018558.Spec : Prop :=
  ∀ n, (P3123399910908018558.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P1070762620768105014

`∑[abs(T(n-1,k))]+a(n-1)` with `a(0)=1`
-/

namespace A060432.P1070762620768105014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A060432.P1070762620768105014

namespace A060432

/-- `∑[abs(T(n-1,k))]+a(n-1)` -/
def P1070762620768105014.Spec : Prop :=
  ∀ n, (P1070762620768105014.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P13502354988010290656

`abs(∑[comp[C(n, 2)]-(n+1)])`
-/

namespace A060432.P13502354988010290656
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A060432.P13502354988010290656

namespace A060432

/-- `abs(∑[comp[C(n, 2)]-(n+1)])` -/
def P13502354988010290656.Spec : Prop :=
  ∀ n, P13502354988010290656.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P11860532202929901387

`abs(∑[comp[C(n, 2)-1]-n])`
-/

namespace A060432.P11860532202929901387
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A060432.P11860532202929901387

namespace A060432

/-- `abs(∑[comp[C(n, 2)-1]-n])` -/
def P11860532202929901387.Spec : Prop :=
  ∀ n, P11860532202929901387.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P6001493288098074712

`∑[comp[C(n, 2)]]-∑[n+1]`
-/

namespace A060432.P6001493288098074712
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A060432.P6001493288098074712

namespace A060432

/-- `∑[comp[C(n, 2)]]-∑[n+1]` -/
def P6001493288098074712.Spec : Prop :=
  ∀ n, P6001493288098074712.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P10267372208267117333

`∑[comp[∑[n]]-n]+xor(n, -1)`
-/

namespace A060432.P10267372208267117333
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Int.xor (n : ℤ) (-1)

end

end A060432.P10267372208267117333

namespace A060432

/-- `∑[comp[∑[n]]-n]+xor(n, -1)` -/
def P10267372208267117333.Spec : Prop :=
  ∀ n, P10267372208267117333.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P9105343734470789484

`-∑[-(comp[∑[n]]+xor(n, -1))]`
-/

namespace A060432.P9105343734470789484
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) + Int.xor (n : ℤ) (-1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060432.P9105343734470789484

namespace A060432

/-- `-∑[-(comp[∑[n]]+xor(n, -1))]` -/
def P9105343734470789484.Spec : Prop :=
  ∀ n, P9105343734470789484.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P4726494735622752189

`∑[a(n-a(n-1))+1]` with `a(0)=1`
-/

namespace A060432.P4726494735622752189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - f1 (n - 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060432.P4726494735622752189

namespace A060432

/-- `∑[a(n-a(n-1))+1]` -/
def P4726494735622752189.Spec : Prop :=
  ∀ n, (P4726494735622752189.a n : ℤ) = A060432 (n + 1)

end A060432

/-! ## A060432.P12514586934393280697

`and(∑[comp[C(n, 2)-1]-n], -1)`
-/

namespace A060432.P12514586934393280697
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (-1)

end

end A060432.P12514586934393280697

namespace A060432

/-- `and(∑[comp[C(n, 2)-1]-n], -1)` -/
def P12514586934393280697.Spec : Prop :=
  ∀ n, P12514586934393280697.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P9339195952404367465

`round(a(n-1)+sqrt(2*n+1))` with `a(0)=1`
-/

namespace A060432.P9339195952404367465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) + Real.sqrt (2 * n + 1 : ℝ))

end

end A060432.P9339195952404367465

namespace A060432

/-- `round(a(n-1)+sqrt(2*n+1))` -/
def P9339195952404367465.Spec : Prop :=
  ∀ n, P9339195952404367465.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P16699585883668265336

`floor(a(n-1)+(a(n-1)+(a(n-1)+n)/2)/n)` with `a(0)=1`
-/

namespace A060432.P16699585883668265336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + ((a (n - 1) : ℚ) + (a (n - 1) + (n : ℤ) : ℚ) / 2) / (n : ℚ)⌋

end

end A060432.P16699585883668265336

namespace A060432

/-- `floor(a(n-1)+(a(n-1)+(a(n-1)+n)/2)/n)` -/
def P16699585883668265336.Spec : Prop :=
  ∀ n, P16699585883668265336.a n = A060432 (n + 1)

end A060432

/-! ## A060432.P14279358558731055780

`∑[A111650(n+1)]/2`
-/

namespace A060432.P14279358558731055780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111650 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A060432.P14279358558731055780

namespace A060432

/-- `∑[A111650(n+1)]/2` -/
def P14279358558731055780.Spec : Prop :=
  ∀ n, P14279358558731055780.a n = (A060432 (n + 1) : ℚ)

end A060432

/-! ## A060432.P18135681116095680305

`A006463(n+1)+n+1`
-/

namespace A060432.P18135681116095680305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006463 (n + 1) + (n + 1 : ℤ)

end

end A060432.P18135681116095680305

namespace A060432

/-- `A006463(n+1)+n+1` -/
def P18135681116095680305.Spec : Prop :=
  ∀ n, P18135681116095680305.a n = A060432 (n + 1)

end A060432

/-!
# A060433: a(n) is the smallest odd number that can be represented as the sum of one or more consecutive primes in n ways.

The programs for A060433, there is no canonical definition to state claims against.
-/

/-! ## A060433.P9320214926420389045

`p?[or(1, A054859(n))]`
-/

namespace A060433.P9320214926420389045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A054859 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060433.P9320214926420389045

/-! ## A060433.P5576339572669928063

`A058343(n)+p?[A054859(n)]`
-/

namespace A060433.P5576339572669928063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058343 n + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060433.P5576339572669928063

/-!
# A060434: An inverse to Mertens's function: smallest k >= 2 such that Mertens's function |M(k)| (see A002321) is equal to n.

The programs for A060434, there is no canonical definition to state claims against.
-/

/-! ## A060434.P9281133899732906573

`∪[A051401(A187829(n+1)), A125610(3*n+1)]`
-/

namespace A060434.P9281133899732906573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051401 (A187829 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125610 (3 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060434.P9281133899732906573

/-! ## A060434.P10587625535032168168

`A194287(∏[∑{d}[n+1, #]]+1)`
-/

namespace A060434.P10587625535032168168
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194287 (∏ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A060434.P10587625535032168168

/-!
# A060435: Number of functions f: {1,2,...,n} -> {1,2,...,n} with even cycles only.

The programs for A060435, there is no canonical definition to state claims against.
-/

/-! ## A060435.P7165270596212487536

`A116956(n)-A202013(n)`
-/

namespace A060435.P7165270596212487536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116956 n - A202013 n

end

end A060435.P7165270596212487536

/-! ## A060435.P7704195383621670093

`A246609(∑[n]+2)`
-/

namespace A060435.P7704195383621670093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246609 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A060435.P7704195383621670093

/-! ## A060435.P13584362927401197605

`A246609(A133263(n))+A000007(n)`
-/

namespace A060435.P13584362927401197605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246609 (A133263 n).toNat + A000007 n

end

end A060435.P13584362927401197605

/-! ## A060435.P5268568738325238725

`A246609(A133263(n))+A151934(n)`
-/

namespace A060435.P5268568738325238725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246609 (A133263 n).toNat + A151934 n

end

end A060435.P5268568738325238725

/-! ## A060435.P12589094695671470011

`or(A059841(n), A246609(A133263(n)))`
-/

namespace A060435.P12589094695671470011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A059841 n) (A246609 (A133263 n).toNat)

end

end A060435.P12589094695671470011

/-!
# A060436: Numerator of Sum_{k=1..n} d(k)/k, where d() = A000005().

The programs for A060436, there is no canonical definition to state claims against.
-/

/-! ## A060436.P10796370005757575177

`A295311(A356297(n+1))`
-/

namespace A060436.P10796370005757575177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295311 (A356297 (n + 1)).toNat

end

end A060436.P10796370005757575177

/-! ## A060436.P11799645350994539990

`A093527(A356297(n+1)-1)`
-/

namespace A060436.P11799645350994539990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093527 (A356297 (n + 1) - 1).toNat

end

end A060436.P11799645350994539990

/-!
# A060437: a(n) is the number of different degrees in the sequence of the degrees of the irreducible representations of the symmetric group S_n, i.e., count each degree only once.

The programs for A060437, there is no canonical definition to state claims against.
-/

/-! ## A060437.P13497905206207622155

`A318558(n+1)+A060426(n+1)`
-/

namespace A060437.P13497905206207622155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318558 (n + 1) + A060426 (n + 1)

end

end A060437.P13497905206207622155

/-! ## A060437.P15989739361335878860

`Δ[record[n-A224653(n+1)]]`
-/

namespace A060437.P15989739361335878860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A224653 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060437.P15989739361335878860

/-! ## A060437.P2984679224690285558

`Δ[eq[1, A224653(n+1)]]`
-/

namespace A060437.P2984679224690285558
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224653 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A060437.P2984679224690285558

/-!
# A060438: Triangle T(n,k), 1 <= k <= n, giving maximal size of binary code of length n and covering radius k.

The programs for A060438, there is no canonical definition to state claims against.
-/

/-! ## A060438.P11993718096767881923

`A130335(A113088(n))`
-/

namespace A060438.P11993718096767881923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130335 (A113088 n).toNat

end

end A060438.P11993718096767881923

/-! ## A060438.P11908061229861030042

`A114575(A134032(n+1))`
-/

namespace A060438.P11908061229861030042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114575 (A134032 (n + 1)).toNat

end

end A060438.P11908061229861030042

/-! ## A060438.P11582479983891481893

`A309228(A134275(n+1))`
-/

namespace A060438.P11582479983891481893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309228 (A134275 (n + 1)).toNat

end

end A060438.P11582479983891481893

/-! ## A060438.P5614857166331409335

`A117277(A136234(n)+3)`
-/

namespace A060438.P5614857166331409335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117277 (A136234 n + 3).toNat

end

end A060438.P5614857166331409335

/-! ## A060438.P18173340310825877128

`A060447(A060439(n+1)+1)`
-/

namespace A060438.P18173340310825877128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060447 (A060439 (n + 1) + 1).toNat

end

end A060438.P18173340310825877128

/-!
# A060439: Triangle T(n,k), 1 <= k <= n, giving maximal size of ternary code of length n and covering radius k.

The programs for A060439, there is no canonical definition to state claims against.
-/

/-! ## A060439.P6794535739480183924

`ceil(A135896(n)/A000203(A135894(n)))`
-/

namespace A060439.P6794535739480183924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135896 n : ℚ) / (A000203 (A135894 n).toNat : ℚ)⌉

end

end A060439.P6794535739480183924

/-!
# A060441: Triangle T(n,k), n >= 0, in which n-th row (for n >= 3) lists prime factors of Fibonacci(n) (see A000045), with repetition.

The programs for A060441, there is no canonical definition to state claims against.
-/

/-! ## A060441.P13063152495849908930

`A060442(A187829(n+1)-A035441(n+1))`
-/

namespace A060441.P13063152495849908930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060442 (A187829 (n + 1) - A035441 (n + 1)).toNat

end

end A060441.P13063152495849908930

/-!
# A060442: Triangle T(n,k), n >= 0, in which n-th row (for n >= 3) lists prime factors of Fibonacci(n) (see A000045), without repetition.

The programs for A060442, there is no canonical definition to state claims against.
-/

/-! ## A060442.P422582368764111694

`A060441(lt[n, A094463(3*n+5)])`
-/

namespace A060442.P422582368764111694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094463 (3 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060441 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A060442.P422582368764111694

/-!
# A060444: Table T(n,k) in which n-th row lists prime factors of 2^n + 1 (n >= 0), without repetition.

The programs for A060444, there is no canonical definition to state claims against.
-/

/-! ## A060444.P1154760262998804395

`p?[A374237(n)]`
-/

namespace A060444.P1154760262998804395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060444.P1154760262998804395

/-! ## A060444.P10617664583572302429

`filter[A374237(n), A010051(#)]`
-/

namespace A060444.P10617664583572302429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A060444.P10617664583572302429

/-! ## A060444.P16604809279721085821

`filter[A374237(n), A323153(#)]`
-/

namespace A060444.P16604809279721085821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A060444.P16604809279721085821

/-! ## A060444.P12071129954707635609

`filter[A374237(n), A324823(#)]`
-/

namespace A060444.P12071129954707635609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324823 (f1 j).toNat = 1) n)

end

end A060444.P12071129954707635609

/-! ## A060444.P7434581913714848718

`filter[A374237(n), A327861(#)]`
-/

namespace A060444.P7434581913714848718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A060444.P7434581913714848718

/-!
# A060445: "Dropping time" in 3x+1 problem starting at 2n+1 (number of steps to reach a lower number than starting value). Also called glide(2n+1).

The programs for A060445, there is no canonical definition to state claims against.
-/

/-! ## A060445.P96679556830101650

`A204399(A122458(n))+A122458(n)`
-/

namespace A060445.P96679556830101650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204399 (A122458 n).toNat + A122458 n

end

end A060445.P96679556830101650

/-! ## A060445.P10052728832665670341

`A102419(Δ[n²])`
-/

namespace A060445.P10052728832665670341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102419 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A060445.P10052728832665670341

/-! ## A060445.P9119334904940649972

`A074473(Δ[n²])-1`
-/

namespace A060445.P9119334904940649972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074473 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A060445.P9119334904940649972

/-! ## A060445.P10690099845539378323

`A023443(A074473(1+2*n))`
-/

namespace A060445.P10690099845539378323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A074473 (1 + 2 * n)).toNat

end

end A060445.P10690099845539378323

/-! ## A060445.P1062230355790841057

`A126241(2*n+1)+A122458(n)`
-/

namespace A060445.P1062230355790841057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126241 (2 * n + 1) + A122458 n

end

end A060445.P1062230355790841057

/-!
# A060446: Number of ways to color vertices of a pentagon using <= n colors, allowing rotations and reflections.

The programs for A060446, the canonical program `A060446.P3734773456886322815` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060446 has offset 0).

The definition of A060446 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060446.P6357131563141394859

`n*(n²+1)*(n²+4)/10`
-/

namespace A060446.P6357131563141394859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n ^ 2 + 1) * (n ^ 2 + 4) : ℚ) / 10

end

end A060446.P6357131563141394859

namespace A060446

/-- `n*(n²+1)*(n²+4)/10` -/
def P6357131563141394859.Spec : Prop :=
  ∀ n, P6357131563141394859.a n = (A060446 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6357131563141394859.correct : P6357131563141394859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060446, Nat.add_sub_cancel, A060446.P6357131563141394859.a, A060446.P3734773456886322815.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060446

/-! ## A060446.P3734773456886322815

`ogf((x+2x^2+6x^3+2x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060446

/-- `ogf((x+2x^2+6x^3+2x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3734773456886322815.Spec : Prop :=
  ∀ n, P3734773456886322815.a n = A060446 n

theorem P3734773456886322815.correct : P3734773456886322815.Spec := by
  intro n
  simp only [A060446]

end A060446

/-! ## A060446.P11021473009228500610

`n/10*A156798(n)`
-/

namespace A060446.P11021473009228500610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 10 * (A156798 n : ℚ)

end

end A060446.P11021473009228500610

namespace A060446

/-- `n/10*A156798(n)` -/
def P11021473009228500610.Spec : Prop :=
  ∀ n, P11021473009228500610.a n = (A060446 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11021473009228500610.correct : P11021473009228500610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060446] [A060446.P11021473009228500610.a, A060446.P3734773456886322815.a] [A156798, A156798.P10525748190720154864.a]

end A060446

/-! ## A060446.P11248648221208601731

`∑[∑[A280058(n)]]+n^3`
-/

namespace A060446.P11248648221208601731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280058 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 3 : ℤ)

end

end A060446.P11248648221208601731

namespace A060446

/-- `∑[∑[A280058(n)]]+n^3` -/
def P11248648221208601731.Spec : Prop :=
  ∀ n, P11248648221208601731.a n = A060446 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11248648221208601731.correct : P11248648221208601731.Spec := by
  sequence_tactic Tactics.window7_closers_references [A060446] [A060446.P11248648221208601731.f2, A060446.P11248648221208601731.f1, A060446.P11248648221208601731.a, A060446.P3734773456886322815.a] [A280058, A280058.P16968223727792884466.a]

end A060446

/-! ## A060446.P16873024518276158740

`∑[A212135(n)+A002061(n)]-1`
-/

namespace A060446.P16873024518276158740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212135 n + A002061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A060446.P16873024518276158740

namespace A060446

/-- `∑[A212135(n)+A002061(n)]-1` -/
def P16873024518276158740.Spec : Prop :=
  ∀ n, P16873024518276158740.a n = A060446 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16873024518276158740.correct : P16873024518276158740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060446] [A060446.P16873024518276158740.f1, A060446.P16873024518276158740.a, A060446.P3734773456886322815.a] [A002061, A002061.P13016590216674735232.a, A212135, A212135.P13883141854860914440.a]

end A060446

/-! ## A060446.P13145941731076720498

`A006003(n)+∑[3*A006325(n)]`
-/

namespace A060446.P13145941731076720498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006003 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060446.P13145941731076720498

namespace A060446

/-- `A006003(n)+∑[3*A006325(n)]` -/
def P13145941731076720498.Spec : Prop :=
  ∀ n, P13145941731076720498.a n = A060446 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13145941731076720498.correct : P13145941731076720498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060446] [A060446.P13145941731076720498.f1, A060446.P13145941731076720498.a, A060446.P3734773456886322815.a] [A006003, A006003.P11212673743670392388.a, A006325, A006325.P18271760623299916430.a]

end A060446

/-! ## A060446.P7275314955925706396

`A005900(n)+∑[A163102(n)]-A163102(n)`
-/

namespace A060446.P7275314955925706396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163102 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n + (∑ j ∈ Finset.range (n + 1), f1 j - A163102 n)

end

end A060446.P7275314955925706396

namespace A060446

/-- `A005900(n)+∑[A163102(n)]-A163102(n)` -/
def P7275314955925706396.Spec : Prop :=
  ∀ n, P7275314955925706396.a n = A060446 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7275314955925706396.correct : P7275314955925706396.Spec := by
  sequence_tactic Tactics.window7_closers_references [A060446] [A060446.P7275314955925706396.f1, A060446.P7275314955925706396.a, A060446.P3734773456886322815.a] [A005900, A005900.P11090799480023705185.a, A163102, A163102.P18078649972256092389.a]

end A060446

/-! ## A060446.P6403536733911675447

`n^3+3*A210569(n+1)`
-/

namespace A060446.P6403536733911675447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) + 3 * A210569 (n + 1)

end

end A060446.P6403536733911675447

namespace A060446

/-- `n^3+3*A210569(n+1)` -/
def P6403536733911675447.Spec : Prop :=
  ∀ n, P6403536733911675447.a n = A060446 n

end A060446

/-! ## A060446.P4692454625621097754

`A300847(n+2)+n^3`
-/

namespace A060446.P4692454625621097754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300847 (n + 2) + (n ^ 3 : ℤ)

end

end A060446.P4692454625621097754

namespace A060446

/-- `A300847(n+2)+n^3` -/
def P4692454625621097754.Spec : Prop :=
  ∀ n, P4692454625621097754.a n = A060446 n

end A060446

/-! ## A060446.P11539831298815675942

`∑[A056220(A000124(n)-n)]-1`
-/

namespace A060446.P11539831298815675942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (A000124 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A060446.P11539831298815675942

namespace A060446

/-- `∑[A056220(A000124(n)-n)]-1` -/
def P11539831298815675942.Spec : Prop :=
  ∀ n, P11539831298815675942.a n = A060446 n

end A060446

/-!
# A060448: Each c(i) is "multiply" (*) or "divide" (/); d(1) = 1 < d(2) < ... < d(m) = n are the divisors of n; a(n) is number of choices for c(1), ..., c(m-1) so that d(1) c(1) d(2) c(2) d(3), .., c(m-1) d(m) is an integer.

The programs for A060448, there is no canonical definition to state claims against.
-/

/-! ## A060448.P18028073717019435001

`A322705(∏{e}[n+1, #+1])%17`
-/

namespace A060448.P18028073717019435001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322705 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))) 17

end

end A060448.P18028073717019435001

/-! ## A060448.P6805670128815946805

`A129363(∏{e}[n+1, #+1]!)+1`
-/

namespace A060448.P6805670128815946805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129363 (Nat.factorial (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))) + 1

end

end A060448.P6805670128815946805

/-! ## A060448.P11195243216058898524

`A322705(∑{d}[n+1, ceil(1/#)])%(-17)`
-/

namespace A060448.P11195243216058898524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322705 (∑ d ∈ Nat.divisors (f1 n), ⌈1 / (d : ℚ)⌉).toNat) (-17)

end

end A060448.P11195243216058898524

/-! ## A060448.P3423700976913796325

`A322705(-∑{d}[n+1, or(#, -1)])%(-17)`
-/

namespace A060448.P3423700976913796325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322705 (-(∑ d ∈ Nat.divisors (f1 n), Int.lor (d : ℤ) (-1))).toNat) (-17)

end

end A060448.P3423700976913796325

/-! ## A060448.P17053599782136946165

`A075458(A325765(n)²)`
-/

namespace A060448.P17053599782136946165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075458 (A325765 n ^ 2).toNat

end

end A060448.P17053599782136946165

/-!
# A060449: Generalized Mills numbers: a(n) = floor(c^(b^n)) where c=4.4, b=1.179.

The programs for A060449, there is no canonical definition to state claims against.
-/

/-! ## A060449.P9375821039857676283

`A320056(a(n-1)-n)` with `a(0)=5`
-/

namespace A060449.P9375821039857676283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A320056 (a (n - 1) - (n : ℤ)).toNat

end

end A060449.P9375821039857676283

/-! ## A060449.P8369802064730194375

`A246955(a(n-1)-n)` with `a(0)=5, a(1)=7`
-/

namespace A060449.P8369802064730194375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 7] fun n a =>
  A246955 (a (n - 1) - (n : ℤ)).toNat

end

end A060449.P8369802064730194375

/-! ## A060449.P3816337826295705086

`A320055(a(n-1)+1-n)` with `a(0)=5`
-/

namespace A060449.P3816337826295705086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A320055 (a (n - 1) + (1 - (n : ℤ))).toNat

end

end A060449.P3816337826295705086

/-!
# A060450: Triangle T(n,k) (1 <= k <= n) giving smallest covering radius of any [n,k] binary linear code.

The programs for A060450, there is no canonical definition to state claims against.
-/

/-! ## A060450.P12248436874424364815

`ceil(A025581(n)/A099260(A250662(n)))`
-/

namespace A060450.P12248436874424364815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A025581 n : ℚ) / (A099260 (A250662 n).toNat : ℚ)⌉

end

end A060450.P12248436874424364815

/-! ## A060450.P1587100998732495730

`ceil(A025581(n)/A029653(A102480(n)))`
-/

namespace A060450.P1587100998732495730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A025581 n : ℚ) / (A029653 (A102480 n).toNat : ℚ)⌉

end

end A060450.P1587100998732495730

/-! ## A060450.P12495925563102588482

`A071325(A284457(n+1))`
-/

namespace A060450.P12495925563102588482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071325 (A284457 (n + 1)).toNat

end

end A060450.P12495925563102588482

/-! ## A060450.P13953619582334542438

`ceil((row(n)-col(n))/2)%A334329(n+1)`
-/

namespace A060450.P13953619582334542438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) / 2⌉ (A334329 (n + 1))

end

end A060450.P13953619582334542438

/-! ## A060450.P18317542910273795054

`A244415(A025626(n+1))`
-/

namespace A060450.P18317542910273795054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244415 (A025626 (n + 1)).toNat

end

end A060450.P18317542910273795054

/-!
# A060452: Let v = (1,4,9,...,n^2), x = (0,1,2,4,6,...) [first n terms of A002620]; a(n) = v.v * x.x - (v.x)^2.

The programs for A060452, the canonical program `A060452.P14251113797790981094` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060452 has offset 1).

The definition of A060452 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060452.P14251113797790981094

`ogf((x+5x^2+26x^3+39x^4+66x^5+39x^6+26x^7+5x^8+x^9)/(1-x-6x^2+6x^3+15x^4-15x^5-20x^6+20x^7+15x^8-15x^9-6x^10+6x^11+x^12-x^13))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060452

/-- `ogf((x+5x^2+26x^3+39x^4+66x^5+39x^6+26x^7+5x^8+x^9)/(1-x-6x^2+6x^3+15x^4-15x^5-20x^6+20x^7+15x^8-15x^9-6x^10+6x^11+x^12-x^13))` -/
def P14251113797790981094.Spec : Prop :=
  ∀ n, P14251113797790981094.a n = A060452 (n + 1)

theorem P14251113797790981094.correct : P14251113797790981094.Spec := by
  intro n
  simp only [A060452, Nat.add_sub_cancel]

end A060452

/-! ## A060452.P6245527469881816587

`A060454(abs(1-n))%A280776(n)`
-/

namespace A060452.P6245527469881816587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060454 |1 - (n : ℤ)|.toNat) (A280776 n)

end

end A060452.P6245527469881816587

namespace A060452

/-- `A060454(abs(1-n))%A280776(n)` -/
def P6245527469881816587.Spec : Prop :=
  ∀ n, P6245527469881816587.a n = A060452 (n + 1)

end A060452

/-! ## A060452.P13443028331277227974

`A060454(A064524(n))%A059723(n)`
-/

namespace A060452.P13443028331277227974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060454 (A064524 n).toNat) (A059723 n)

end

end A060452.P13443028331277227974

namespace A060452

/-- `A060454(A064524(n))%A059723(n)` -/
def P13443028331277227974.Spec : Prop :=
  ∀ n, P13443028331277227974.a n = A060452 (n + 1)

end A060452

/-!
# A060453: Dot product of the squares and the quarter-squares: a(n) = sum(i=1..n, i^2 * floor(i^2/4)).

The programs for A060453, the canonical program `A060453.P7824449851342408606` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060453 has offset 1).

The definition of A060453 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060453.P7824449851342408606

`ogf((4x+10x^2+20x^3+10x^4+4x^5)/(1-3x+8x^3-6x^4-6x^5+8x^6-3x^8+x^9))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060453

/-- `ogf((4x+10x^2+20x^3+10x^4+4x^5)/(1-3x+8x^3-6x^4-6x^5+8x^6-3x^8+x^9))` -/
def P7824449851342408606.Spec : Prop :=
  ∀ n, P7824449851342408606.a n = A060453 (n + 1)

theorem P7824449851342408606.correct : P7824449851342408606.Spec := by
  intro n
  simp only [A060453, Nat.add_sub_cancel]

end A060453

/-! ## A060453.P5349482277634510519

`∑[∑[∑[lcm(2, n)]]*(n+1)]`
-/

namespace A060453.P5349482277634510519
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060453.P5349482277634510519

namespace A060453

/-- `∑[∑[∑[lcm(2, n)]]*(n+1)]` -/
def P5349482277634510519.Spec : Prop :=
  ∀ n, (P5349482277634510519.a n : ℤ) = A060453 (n + 1)

end A060453

/-! ## A060453.P223368846436107145

`∑[(n+1)²*∑[ceil(n/2)]]`
-/

namespace A060453.P223368846436107145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060453.P223368846436107145

namespace A060453

/-- `∑[(n+1)²*∑[ceil(n/2)]]` -/
def P223368846436107145.Spec : Prop :=
  ∀ n, P223368846436107145.a n = A060453 (n + 1)

end A060453

/-! ## A060453.P10197261686198055615

`∑[(n+1)²*∑[n-a(n-1)]]` with `a(0)=0`
-/

namespace A060453.P10197261686198055615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (n : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060453.P10197261686198055615

namespace A060453

/-- `∑[(n+1)²*∑[n-a(n-1)]]` -/
def P10197261686198055615.Spec : Prop :=
  ∀ n, P10197261686198055615.a n = A060453 (n + 1)

end A060453

/-! ## A060453.P16050485845438341765

`ceil(∑[∑[∑[n%2]]/(1/(n+1))²])`
-/

namespace A060453.P16050485845438341765
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / (1 / (n + 1 : ℚ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A060453.P16050485845438341765

namespace A060453

/-- `ceil(∑[∑[∑[n%2]]/(1/(n+1))²])` -/
def P16050485845438341765.Spec : Prop :=
  ∀ n, P16050485845438341765.a n = A060453 (n + 1)

end A060453

/-! ## A060453.P4775171914656047327

`∑[A210379(n)]/2`
-/

namespace A060453.P4775171914656047327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210379 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A060453.P4775171914656047327

namespace A060453

/-- `∑[A210379(n)]/2` -/
def P4775171914656047327.Spec : Prop :=
  ∀ n, P4775171914656047327.a n = (A060453 (n + 1) : ℚ)

end A060453

/-! ## A060453.P16153761240374526152

`2*∑[(n+1)*∑[A001318(n)]]`
-/

namespace A060453.P16153761240374526152
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060453.P16153761240374526152

namespace A060453

/-- `2*∑[(n+1)*∑[A001318(n)]]` -/
def P16153761240374526152.Spec : Prop :=
  ∀ n, P16153761240374526152.a n = A060453 (n + 1)

end A060453

/-! ## A060453.P18174280831205192745

`∑[A189889((n+1)²)]-1`
-/

namespace A060453.P18174280831205192745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189889 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A060453.P18174280831205192745

namespace A060453

/-- `∑[A189889((n+1)²)]-1` -/
def P18174280831205192745.Spec : Prop :=
  ∀ n, P18174280831205192745.a n = A060453 (n + 1)

end A060453

/-!
# A060454: Consider the line segment in R^n from the origin to the point v = (1,4,9,...,n^2); let d = squared distance to this line from the closest point of Z^n (excluding the endpoints). Sequence gives d times v.v.

The programs for A060454, there is no canonical definition to state claims against.
-/

/-! ## A060454.P13035799987633760763

`A060452(n+2)%(A093472(n)^3)`
-/

namespace A060454.P13035799987633760763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060452 (n + 2)) (A093472 n ^ 3)

end

end A060454.P13035799987633760763

/-! ## A060454.P13722392510190412659

`A060452(n+2)+A000038(A283613(n))`
-/

namespace A060454.P13722392510190412659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060452 (n + 2) + A000038 (A283613 n).toNat

end

end A060454.P13722392510190412659

/-! ## A060454.P4946383686849423962

`A060452(n+2)%A005897(A008527(n))`
-/

namespace A060454.P4946383686849423962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060452 (n + 2)) (A005897 (A008527 n).toNat)

end

end A060454.P4946383686849423962

/-! ## A060454.P15619065558820638433

`A060452(n+2)+A000038(A032581(n+3))`
-/

namespace A060454.P15619065558820638433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060452 (n + 2) + A000038 (A032581 (n + 3)).toNat

end

end A060454.P15619065558820638433

/-! ## A060454.P2652226779519628443

`A014577(A056798(n+1))*A060452(n+2)`
-/

namespace A060454.P2652226779519628443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 (A056798 (n + 1)).toNat * A060452 (n + 2)

end

end A060454.P2652226779519628443

/-!
# A060455: 7th-order Fibonacci numbers with a(0)=...=a(6)=1.

The programs for A060455, the canonical program `A060455.P7967419117068787755` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060455 has offset 0).

The definition of A060455 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060455.P7967419117068787755

`ogf((1-x^2-2x^3-3x^4-4x^5-5x^6)/(1-x-x^2-x^3-x^4-x^5-x^6-x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060455

/-- `ogf((1-x^2-2x^3-3x^4-4x^5-5x^6)/(1-x-x^2-x^3-x^4-x^5-x^6-x^7))` -/
def P7967419117068787755.Spec : Prop :=
  ∀ n, P7967419117068787755.a n = A060455 n

theorem P7967419117068787755.correct : P7967419117068787755.Spec := by
  intro n
  simp only [A060455]

end A060455

/-! ## A060455.P4266831282268228762

`2*A066178(n+1)-A104621(n+1)`
-/

namespace A060455.P4266831282268228762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066178 (n + 1) - A104621 (n + 1)

end

end A060455.P4266831282268228762

namespace A060455

/-- `2*A066178(n+1)-A104621(n+1)` -/
def P4266831282268228762.Spec : Prop :=
  ∀ n, P4266831282268228762.a n = A060455 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4266831282268228762.correct : P4266831282268228762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060455, Nat.add_sub_cancel, A060455.P4266831282268228762.a, A060455.P7967419117068787755.a, A066178, A066178.P9650228280100825632.a, A104621, A104621.P9308796022106807956.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 15 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, 0, -1, -2, -3, -4, -5] [1, -1, -1, -1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 0, 0, 0, 1] [1, -3, 1, 1, 1, 1, 1, 1, 3, -1, -1, -1, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega, show m + 15 - 13 = m + 2 by omega, show m + 15 - 14 = m + 1 by omega, show m + 15 - 15 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 16) [7, -6, -5, -4, -3, -2, -1] [1, -1, -1, -1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 0, 0, 0, 1] [1, -3, 1, 1, 1, 1, 1, 1, 3, -1, -1, -1, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 16 - 1 = m + 15 by omega, show m + 16 - 2 = m + 14 by omega, show m + 16 - 3 = m + 13 by omega, show m + 16 - 4 = m + 12 by omega, show m + 16 - 5 = m + 11 by omega, show m + 16 - 6 = m + 10 by omega, show m + 16 - 7 = m + 9 by omega, show m + 16 - 8 = m + 8 by omega, show m + 16 - 9 = m + 7 by omega, show m + 16 - 10 = m + 6 by omega, show m + 16 - 11 = m + 5 by omega, show m + 16 - 12 = m + 4 by omega, show m + 16 - 13 = m + 3 by omega, show m + 16 - 14 = m + 2 by omega, show m + 16 - 15 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 8 = m + 3 by omega, show m + 3 < m + 11 by omega, show m + 12 - 1 = m + 11 by omega, show m + 11 < m + 12 by omega, show m + 12 - 8 = m + 4 by omega, show m + 4 < m + 12 by omega, show m + 13 - 1 = m + 12 by omega, show m + 12 < m + 13 by omega, show m + 13 - 8 = m + 5 by omega, show m + 5 < m + 13 by omega, show m + 14 - 1 = m + 13 by omega, show m + 13 < m + 14 by omega, show m + 14 - 8 = m + 6 by omega, show m + 6 < m + 14 by omega, show m + 15 - 1 = m + 14 by omega, show m + 14 < m + 15 by omega, show m + 15 - 8 = m + 7 by omega, show m + 7 < m + 15 by omega, show m + 16 - 1 = m + 15 by omega, show m + 15 < m + 16 by omega, show m + 16 - 8 = m + 8 by omega, show m + 8 < m + 16 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060455

/-! ## A060455.P4442804948623674823

`A268129(A123526(n+2))`
-/

namespace A060455.P4442804948623674823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268129 (A123526 (n + 2)).toNat

end

end A060455.P4442804948623674823

namespace A060455

/-- `A268129(A123526(n+2))` -/
def P4442804948623674823.Spec : Prop :=
  ∀ n, P4442804948623674823.a n = A060455 n

end A060455

/-! ## A060455.P16468993058918061508

`A106609(A106609(ceil(3*2^(n-3)))+1)`
-/

namespace A060455.P16468993058918061508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (A106609 ⌈3 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌉.toNat + 1).toNat

end

end A060455.P16468993058918061508

namespace A060455

/-- `A106609(A106609(ceil(3*2^(n-3)))+1)` -/
def P16468993058918061508.Spec : Prop :=
  ∀ n, P16468993058918061508.a n = A060455 n

end A060455

/-! ## A060455.P13676272609435803758

`A016921(A009714(n+2)%A339615(3*n+2))`
-/

namespace A060455.P13676272609435803758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (Int.tmod (A009714 (n + 2)) (A339615 (3 * n + 2))).toNat

end

end A060455.P13676272609435803758

namespace A060455

/-- `A016921(A009714(n+2)%A339615(3*n+2))` -/
def P13676272609435803758.Spec : Prop :=
  ∀ n, P13676272609435803758.a n = A060455 n

end A060455

/-!
# A060456: a(n) = floor(exp(Pi*sqrt(n))).

The programs for A060456, there is no canonical definition to state claims against.
-/

/-! ## A060456.P11040550329677357399

`floor(sqrt(A056580(4*n)))`
-/

namespace A060456.P11040550329677357399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A056580 (4 * n))

end

end A060456.P11040550329677357399

/-! ## A060456.P3324209981055387006

`floor(A056580(4*n)/A056580(n))`
-/

namespace A060456.P3324209981055387006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A056580 (4 * n) : ℚ) / (A056580 n : ℚ)⌋

end

end A060456.P3324209981055387006

/-!
# A060457: Number of solutions to y^2 + y = x^3 - x^2 modulo n.

The programs for A060457, there is no canonical definition to state claims against.
-/

/-! ## A060457.P731438128027338974

`A366362(∑[1+n])`
-/

namespace A060457.P731438128027338974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366362 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060457.P731438128027338974

/-!
# A060458: Maximum value seen in the final n decimal digits of 2^j for all values of j.

The programs for A060458, the canonical program `A060458.P4175634444508677456` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060458 has offset 1).

The definition of A060458 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060458.P13083524829472493999

`ogf(8/(1-12x+20x^2))`
-/

namespace A060458.P13083524829472493999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8] [1, -12, 20] n

end

end A060458.P13083524829472493999

namespace A060458

/-- `ogf(8/(1-12x+20x^2))` -/
def P13083524829472493999.Spec : Prop :=
  ∀ n, P13083524829472493999.a n = A060458 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13083524829472493999.correct : P13083524829472493999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060458, Nat.add_sub_cancel, A060458.P13083524829472493999.a, A060458.P4175634444508677456.a, A016134, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [8] [1, -12, 20] [1] [1, -12, 20] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -12, 20] [1] [1, -12, 20] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060458

/-! ## A060458.P16543108276440297731

`10^(n+1)-2^(n+1)`
-/

namespace A060458.P16543108276440297731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ)

end

end A060458.P16543108276440297731

namespace A060458

/-- `10^(n+1)-2^(n+1)` -/
def P16543108276440297731.Spec : Prop :=
  ∀ n, P16543108276440297731.a n = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16543108276440297731.correct : P16543108276440297731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P16543108276440297731.a, A060458.P4175634444508677456.a] [A016134, A016134.P6392671410781912586.a]

end A060458

/-! ## A060458.P4175634444508677456

`8*A016134(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060458

/-- `8*A016134(n)` -/
def P4175634444508677456.Spec : Prop :=
  ∀ n, P4175634444508677456.a n = A060458 (n + 1)

theorem P4175634444508677456.correct : P4175634444508677456.Spec := by
  intro n
  simp only [A060458, Nat.add_sub_cancel]

end A060458

/-! ## A060458.P8773250483089492847

`2^(n+3)*A003463(n+1)`
-/

namespace A060458.P8773250483089492847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 3) : ℤ) * A003463 (n + 1)

end

end A060458.P8773250483089492847

namespace A060458

/-- `2^(n+3)*A003463(n+1)` -/
def P8773250483089492847.Spec : Prop :=
  ∀ n, P8773250483089492847.a n = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8773250483089492847.correct : P8773250483089492847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P8773250483089492847.a, A060458.P4175634444508677456.a] [A003463, A003463.P9179413395597355560.a, A016134, A016134.P6392671410781912586.a]

end A060458

/-! ## A060458.P2550763844432516855

`12*a(n-1)-20*a(n-2)` with `a(0)=8, a(1)=96`
-/

namespace A060458.P2550763844432516855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 96] fun n a =>
  12 * a (n - 1) - 20 * a (n - 2)

end

end A060458.P2550763844432516855

namespace A060458

/-- `12*a(n-1)-20*a(n-2)` -/
def P2550763844432516855.Spec : Prop :=
  ∀ n, P2550763844432516855.a n = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2550763844432516855.correct : P2550763844432516855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P2550763844432516855.a, A060458.P4175634444508677456.a] [A016134, A016134.P6392671410781912586.a]

end A060458

/-! ## A060458.P13691949630293328084

`xor(2^(n+1), 10^(n+1))`
-/

namespace A060458.P13691949630293328084
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 ^ (n + 1)) (10 ^ (n + 1))

end

end A060458.P13691949630293328084

namespace A060458

/-- `xor(2^(n+1), 10^(n+1))` -/
def P13691949630293328084.Spec : Prop :=
  ∀ n, (P13691949630293328084.a n : ℤ) = A060458 (n + 1)

end A060458

/-! ## A060458.P1007315667250474900

`2^n*∑[5*a(n-1)]` with `a(0)=8`
-/

namespace A060458.P1007315667250474900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060458.P1007315667250474900

namespace A060458

/-- `2^n*∑[5*a(n-1)]` -/
def P1007315667250474900.Spec : Prop :=
  ∀ n, (P1007315667250474900.a n : ℤ) = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1007315667250474900.correct : P1007315667250474900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P1007315667250474900.f1, A060458.P1007315667250474900.a, A060458.P4175634444508677456.a] [A016134, A016134.P6392671410781912586.a]

end A060458

/-! ## A060458.P6742345822886288143

`2^(n+1)*A024049(n+1)`
-/

namespace A060458.P6742345822886288143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * A024049 (n + 1)

end

end A060458.P6742345822886288143

namespace A060458

/-- `2^(n+1)*A024049(n+1)` -/
def P6742345822886288143.Spec : Prop :=
  ∀ n, P6742345822886288143.a n = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6742345822886288143.correct : P6742345822886288143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P6742345822886288143.a, A060458.P4175634444508677456.a] [A016134, A016134.P6392671410781912586.a, A024049, A024049.P18010332611898517157.a]

end A060458

/-! ## A060458.P11672003988538738413

`∑[5*a(n-1)]*A000079(n)` with `a(0)=8`
-/

namespace A060458.P11672003988538738413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000079 n

end

end A060458.P11672003988538738413

namespace A060458

/-- `∑[5*a(n-1)]*A000079(n)` -/
def P11672003988538738413.Spec : Prop :=
  ∀ n, P11672003988538738413.a n = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11672003988538738413.correct : P11672003988538738413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P11672003988538738413.f1, A060458.P11672003988538738413.a, A060458.P4175634444508677456.a] [A000079, A000079.P10855139691139572931.a, A016134, A016134.P6392671410781912586.a]

end A060458

/-! ## A060458.P683172867591525349

`∑[A020729(n)]*A020707(n)`
-/

namespace A060458.P683172867591525349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A020707 n

end

end A060458.P683172867591525349

namespace A060458

/-- `∑[A020729(n)]*A020707(n)` -/
def P683172867591525349.Spec : Prop :=
  ∀ n, P683172867591525349.a n = A060458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P683172867591525349.correct : P683172867591525349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060458] [A060458.P683172867591525349.f1, A060458.P683172867591525349.a, A060458.P4175634444508677456.a] [A016134, A016134.P6392671410781912586.a, A020707, A020707.P16024998955381595964.a, A020729, A020729.P10295770726716872561.a]

end A060458

/-!
# A060459: a(n) = (n*(n+1))^3.

The programs for A060459, the canonical program `A060459.P13091624147768298715` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060459 has offset 0).

The definition of A060459 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n*(n+1))^3` (program `A060459.P13091624147768298715`, by `A060459.P13091624147768298715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060459.P13091624147768298715

`(n*(n+1))^3`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060459

/-- `(n*(n+1))^3` -/
def P13091624147768298715.Spec : Prop :=
  ∀ n, (P13091624147768298715.a n : ℤ) = A060459 n

theorem P13091624147768298715.correct : P13091624147768298715.Spec := by
  intro n
  simp only [A060459]

end A060459

/-! ## A060459.P5677200307952425954

`ogf((8x+160x^2+384x^3+160x^4+8x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A060459.P5677200307952425954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 160, 384, 160, 8] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A060459.P5677200307952425954

namespace A060459

/-- `ogf((8x+160x^2+384x^3+160x^4+8x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P5677200307952425954.Spec : Prop :=
  ∀ n, P5677200307952425954.a n = A060459 n

/-- Found by the tactic `generating_function`. -/
theorem P5677200307952425954.correct : P5677200307952425954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060459, Nat.add_sub_cancel, A060459.P5677200307952425954.a, A060459.P13091624147768298715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060459

/-! ## A060459.P3204771579392615089

`lcm(2, ∑[2*n]^3)`
-/

namespace A060459.P3204771579392615089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 3)

end

end A060459.P3204771579392615089

namespace A060459

/-- `lcm(2, ∑[2*n]^3)` -/
def P3204771579392615089.Spec : Prop :=
  ∀ n, (P3204771579392615089.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P5823094057896743295

`root(lcm(n, n+1), 1/3)`
-/

namespace A060459.P5823094057896743295
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.lcm n (n + 1) : ℝ) ^ (1 / ((1 : ℚ) / 3 : ℝ))

end

end A060459.P5823094057896743295

namespace A060459

/-- `root(lcm(n, n+1), 1/3)` -/
def P5823094057896743295.Spec : Prop :=
  ∀ n, P5823094057896743295.a n = (A060459 n : ℝ)

end A060459

/-! ## A060459.P14700839230926129188

`and(-2, (n²+n)^3)`
-/

namespace A060459.P14700839230926129188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) ((n ^ 2 + n) ^ 3 : ℤ)

end

end A060459.P14700839230926129188

namespace A060459

/-- `and(-2, (n²+n)^3)` -/
def P14700839230926129188.Spec : Prop :=
  ∀ n, P14700839230926129188.a n = A060459 n

end A060459

/-! ## A060459.P4460816225854376558

`n*lcm(n², Δ[∑[n]²])`
-/

namespace A060459.P4460816225854376558
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.lcm (n ^ 2 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A060459.P4460816225854376558

namespace A060459

/-- `n*lcm(n², Δ[∑[n]²])` -/
def P4460816225854376558.Spec : Prop :=
  ∀ n, (P4460816225854376558.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P9174917102892869918

`∑[a(n-1)+2]^3` with `a(0)=0`
-/

namespace A060459.P9174917102892869918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A060459.P9174917102892869918

namespace A060459

/-- `∑[a(n-1)+2]^3` -/
def P9174917102892869918.Spec : Prop :=
  ∀ n, (P9174917102892869918.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P17827980964974000808

`abs(∑[a(n-1)-2]^3)` with `a(0)=0`
-/

namespace A060459.P17827980964974000808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(∑ j ∈ Finset.range (n + 1), f1 j) ^ 3|

end

end A060459.P17827980964974000808

namespace A060459

/-- `abs(∑[a(n-1)-2]^3)` -/
def P17827980964974000808.Spec : Prop :=
  ∀ n, P17827980964974000808.a n = A060459 n

end A060459

/-! ## A060459.P2057221065945013276

`-∑[a(n-1)-2]^3` with `a(0)=0`
-/

namespace A060459.P2057221065945013276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((∑ j ∈ Finset.range (n + 1), f1 j) ^ 3)

end

end A060459.P2057221065945013276

namespace A060459

/-- `-∑[a(n-1)-2]^3` -/
def P2057221065945013276.Spec : Prop :=
  ∀ n, P2057221065945013276.a n = A060459 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2057221065945013276.correct : P2057221065945013276.Spec := by
  sequence_tactic Tactics.keepers_merged [A060459] [A060459.P2057221065945013276.f1, A060459.P2057221065945013276.a, A060459.P13091624147768298715.a] []

end A060459

/-! ## A060459.P16770540734811683530

`abs((n+1-record[(n-1)²])^3)`
-/

namespace A060459.P16770540734811683530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n + 1 : ℤ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 3|

end

end A060459.P16770540734811683530

namespace A060459

/-- `abs((n+1-record[(n-1)²])^3)` -/
def P16770540734811683530.Spec : Prop :=
  ∀ n, P16770540734811683530.a n = A060459 n

end A060459

/-! ## A060459.P3100029392046144883

`-(n+1-record[(n-1)²])^3`
-/

namespace A060459.P3100029392046144883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((n + 1 : ℤ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 3)

end

end A060459.P3100029392046144883

namespace A060459

/-- `-(n+1-record[(n-1)²])^3` -/
def P3100029392046144883.Spec : Prop :=
  ∀ n, P3100029392046144883.a n = A060459 n

end A060459

/-! ## A060459.P12391922634899807372

`∑[n]²*xor(1, (2*n+1)²)`
-/

namespace A060459.P12391922634899807372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 * Nat.xor 1 ((2 * n + 1) ^ 2)

end

end A060459.P12391922634899807372

namespace A060459

/-- `∑[n]²*xor(1, (2*n+1)²)` -/
def P12391922634899807372.Spec : Prop :=
  ∀ n, (P12391922634899807372.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P5866983469042163340

`∑[n]²*∑[a(n-1)+8]` with `a(0)=0`
-/

namespace A060459.P5866983469042163340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A060459.P5866983469042163340

namespace A060459

/-- `∑[n]²*∑[a(n-1)+8]` -/
def P5866983469042163340.Spec : Prop :=
  ∀ n, (P5866983469042163340.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P14871914348917517767

`∑[a(n-1)-2]²^(3/2)` with `a(0)=0`
-/

namespace A060459.P14871914348917517767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℝ) ^ ((3 : ℚ) / 2 : ℝ)

end

end A060459.P14871914348917517767

namespace A060459

/-- `∑[a(n-1)-2]²^(3/2)` -/
def P14871914348917517767.Spec : Prop :=
  ∀ n, P14871914348917517767.a n = (A060459 n : ℝ)

end A060459

/-! ## A060459.P12024248050681379493

`2*∑[2*n]²*C(n+1, 2)`
-/

namespace A060459.P12024248050681379493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 * Nat.choose (n + 1) 2)

end

end A060459.P12024248050681379493

namespace A060459

/-- `2*∑[2*n]²*C(n+1, 2)` -/
def P12024248050681379493.Spec : Prop :=
  ∀ n, (P12024248050681379493.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P5170291463536119869

`(∑[n]-∑[a(n-1)-1])^3` with `a(0)=0`
-/

namespace A060459.P5170291463536119869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j) ^ 3

end

end A060459.P5170291463536119869

namespace A060459

/-- `(∑[n]-∑[a(n-1)-1])^3` -/
def P5170291463536119869.Spec : Prop :=
  ∀ n, P5170291463536119869.a n = A060459 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5170291463536119869.correct : P5170291463536119869.Spec := by
  sequence_tactic Tactics.keepers_merged [A060459] [A060459.P5170291463536119869.f1, A060459.P5170291463536119869.f2, A060459.P5170291463536119869.a, A060459.P13091624147768298715.a] []

end A060459

/-! ## A060459.P2951245377042951172

`a(n-1)%4+(n²+n)^3` with `a(0)=0`
-/

namespace A060459.P2951245377042951172
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) % 4 + (n ^ 2 + n) ^ 3

end

end A060459.P2951245377042951172

namespace A060459

/-- `a(n-1)%4+(n²+n)^3` -/
def P2951245377042951172.Spec : Prop :=
  ∀ n, (P2951245377042951172.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P8929794183745562362

`∑[a(n-1)-2]²*∑[2*n]` with `a(0)=0`
-/

namespace A060459.P8929794183745562362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A060459.P8929794183745562362

namespace A060459

/-- `∑[a(n-1)-2]²*∑[2*n]` -/
def P8929794183745562362.Spec : Prop :=
  ∀ n, P8929794183745562362.a n = A060459 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8929794183745562362.correct : P8929794183745562362.Spec := by
  sequence_tactic Tactics.keepers_merged [A060459] [A060459.P8929794183745562362.f1, A060459.P8929794183745562362.f2, A060459.P8929794183745562362.a, A060459.P13091624147768298715.a] []

end A060459

/-! ## A060459.P15824882044935789753

`lcm(2*n, ∑[2*n]²)*∑[2*n]`
-/

namespace A060459.P15824882044935789753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n) ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A060459.P15824882044935789753

namespace A060459

/-- `lcm(2*n, ∑[2*n]²)*∑[2*n]` -/
def P15824882044935789753.Spec : Prop :=
  ∀ n, (P15824882044935789753.a n : ℤ) = A060459 n

end A060459

/-! ## A060459.P16287502431699168311

`((2*n+1)²-1)*C(n+1, 2)²`
-/

namespace A060459.P16287502431699168311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) ^ 2 : ℤ) - 1) * (Nat.choose (n + 1) 2 ^ 2 : ℤ)

end

end A060459.P16287502431699168311

namespace A060459

/-- `((2*n+1)²-1)*C(n+1, 2)²` -/
def P16287502431699168311.Spec : Prop :=
  ∀ n, P16287502431699168311.a n = A060459 n

/-- Found by the tactic `unfold_references`. -/
theorem P16287502431699168311.correct : P16287502431699168311.Spec := by
  intro n
  simp only [A060459, Nat.add_sub_cancel, A060459.P16287502431699168311.a, A060459.P13091624147768298715.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060459

/-!
# A060460: Consider the final n decimal digits of 2^j for all values of j. They are periodic. Sequence gives position (or phase) of the maximal value seen in these n digits.

The programs for A060460, the canonical program `A060460.P1071313539857256782` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060460 has offset 1).

The definition of A060460 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060460.P1071313539857256782

`2*5^n+n+1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060460

/-- `2*5^n+n+1` -/
def P1071313539857256782.Spec : Prop :=
  ∀ n, (P1071313539857256782.a n : ℤ) = A060460 (n + 1)

theorem P1071313539857256782.correct : P1071313539857256782.Spec := by
  intro n
  simp only [A060460, Nat.add_sub_cancel]

end A060460

/-! ## A060460.P6522705337183329853

`ogf((3-9x+2x^2)/(1-7x+11x^2-5x^3))`
-/

namespace A060460.P6522705337183329853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9, 2] [1, -7, 11, -5] n

end

end A060460.P6522705337183329853

namespace A060460

/-- `ogf((3-9x+2x^2)/(1-7x+11x^2-5x^3))` -/
def P6522705337183329853.Spec : Prop :=
  ∀ n, P6522705337183329853.a n = A060460 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6522705337183329853.correct : P6522705337183329853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060460, Nat.add_sub_cancel, A060460.P6522705337183329853.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060460

/-! ## A060460.P8144971013070441282

`5*a(n-1)-(3+4*(n-1))` with `a(0)=3`
-/

namespace A060460.P8144971013070441282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  5 * a (n - 1) - (3 + 4 * ((n : ℤ) - 1))

end

end A060460.P8144971013070441282

namespace A060460

/-- `5*a(n-1)-(3+4*(n-1))` -/
def P8144971013070441282.Spec : Prop :=
  ∀ n, P8144971013070441282.a n = A060460 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8144971013070441282.correct : P8144971013070441282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A060460, Nat.add_sub_cancel, A060460.P8144971013070441282.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A060460, Nat.add_sub_cancel, A060460.P8144971013070441282.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060460

/-! ## A060460.P13177582535284435370

`∑[ogf((3-9x+2x^2)/(1-6x+5x^2))]`
-/

namespace A060460.P13177582535284435370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9, 2] [1, -6, 5] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060460.P13177582535284435370

namespace A060460

/-- `∑[ogf((3-9x+2x^2)/(1-6x+5x^2))]` -/
def P13177582535284435370.Spec : Prop :=
  ∀ n, P13177582535284435370.a n = A060460 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13177582535284435370.correct : P13177582535284435370.Spec := by
  sequence_tactic Tactics.keepers_merged [A060460] [A060460.P13177582535284435370.f1, A060460.P13177582535284435370.a, A060460.P1071313539857256782.a] []

end A060460

/-! ## A060460.P1078610985677414213

`floor(n+1+record[5*T(n-1,k)])` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A060460.P1078610985677414213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060460.P1078610985677414213

namespace A060460

/-- `floor(n+1+record[5*T(n-1,k)])` -/
def P1078610985677414213.Spec : Prop :=
  ∀ n, (P1078610985677414213.a n : ℤ) = A060460 (n + 1)

end A060460

/-! ## A060460.P6353296336779606338

`ceil(n+1+record[5*T(n-1,k)])` with `a(0)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A060460.P6353296336779606338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060460.P6353296336779606338

namespace A060460

/-- `ceil(n+1+record[5*T(n-1,k)])` -/
def P6353296336779606338.Spec : Prop :=
  ∀ n, (P6353296336779606338.a n : ℤ) = A060460 (n + 1)

end A060460

/-! ## A060460.P2614057127558736301

`∑[5*a(n-1)-4]` with `a(0)=3, a(1)=9`
-/

namespace A060460.P2614057127558736301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 9] fun n f1 =>
  5 * f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060460.P2614057127558736301

namespace A060460

/-- `∑[5*a(n-1)-4]` -/
def P2614057127558736301.Spec : Prop :=
  ∀ n, P2614057127558736301.a n = A060460 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2614057127558736301.correct : P2614057127558736301.Spec := by
  sequence_tactic Tactics.keepers_merged [A060460] [A060460.P2614057127558736301.f1, A060460.P2614057127558736301.a, A060460.P1071313539857256782.a] []

end A060460

/-! ## A060460.P887842454929657672

`5*a(n-1)+1-4*n` with `a(0)=3`
-/

namespace A060460.P887842454929657672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  5 * a (n - 1) + 1 - (4 * n : ℤ)

end

end A060460.P887842454929657672

namespace A060460

/-- `5*a(n-1)+1-4*n` -/
def P887842454929657672.Spec : Prop :=
  ∀ n, P887842454929657672.a n = A060460 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P887842454929657672.correct : P887842454929657672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A060460, Nat.add_sub_cancel, A060460.P887842454929657672.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A060460, Nat.add_sub_cancel, A060460.P887842454929657672.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060460

/-! ## A060460.P12834330698564147750

`-xor(5^n+n+5^n, -1)`
-/

namespace A060460.P12834330698564147750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (5 ^ n + n + 5 ^ n : ℤ) (-1)

end

end A060460.P12834330698564147750

namespace A060460

/-- `-xor(5^n+n+5^n, -1)` -/
def P12834330698564147750.Spec : Prop :=
  ∀ n, P12834330698564147750.a n = A060460 (n + 1)

end A060460

/-! ## A060460.P9537706738396587818

`lcm(lcm(2, 5^n)+n+1, (-1)^n)`
-/

namespace A060460.P9537706738396587818
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.lcm 2 (5 ^ n) + n + 1 : ℤ) ((-1) ^ n)

end

end A060460.P9537706738396587818

namespace A060460

/-- `lcm(lcm(2, 5^n)+n+1, (-1)^n)` -/
def P9537706738396587818.Spec : Prop :=
  ∀ n, (P9537706738396587818.a n : ℤ) = A060460 (n + 1)

end A060460

/-! ## A060460.P6881375878815921338

`1-(4*(n-a(n-1))-a(n-1))` with `a(0)=3`
-/

namespace A060460.P6881375878815921338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  1 - (4 * ((n : ℤ) - a (n - 1)) - a (n - 1))

end

end A060460.P6881375878815921338

namespace A060460

/-- `1-(4*(n-a(n-1))-a(n-1))` -/
def P6881375878815921338.Spec : Prop :=
  ∀ n, P6881375878815921338.a n = A060460 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6881375878815921338.correct : P6881375878815921338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A060460, Nat.add_sub_cancel, A060460.P6881375878815921338.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A060460, Nat.add_sub_cancel, A060460.P6881375878815921338.a, A060460.P1071313539857256782.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060460

/-! ## A060460.P12523106720628381307

`Δ[A034478(n)+∑[n]]`
-/

namespace A060460.P12523106720628381307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034478 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060460.P12523106720628381307

namespace A060460

/-- `Δ[A034478(n)+∑[n]]` -/
def P12523106720628381307.Spec : Prop :=
  ∀ n, P12523106720628381307.a n = A060460 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12523106720628381307.correct : P12523106720628381307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060460] [A060460.P12523106720628381307.f2, A060460.P12523106720628381307.f1, A060460.P12523106720628381307.a, A060460.P1071313539857256782.a] [A034478, A034478.P14299507060647208907.a]

end A060460

/-! ## A060460.P1105273088808382083

`Δ[A132079(n)+∑[n]]`
-/

namespace A060460.P1105273088808382083
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132079 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060460.P1105273088808382083

namespace A060460

/-- `Δ[A132079(n)+∑[n]]` -/
def P1105273088808382083.Spec : Prop :=
  ∀ n, P1105273088808382083.a n = A060460 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1105273088808382083.correct : P1105273088808382083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060460] [A060460.P1105273088808382083.f2, A060460.P1105273088808382083.f1, A060460.P1105273088808382083.a, A060460.P1071313539857256782.a] [A132079, A132079.P12034479368124335240.a]

end A060460

/-! ## A060460.P12375753669514296201

`∑[2*A005054(n)+1]`
-/

namespace A060460.P12375753669514296201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005054 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060460.P12375753669514296201

namespace A060460

/-- `∑[2*A005054(n)+1]` -/
def P12375753669514296201.Spec : Prop :=
  ∀ n, P12375753669514296201.a n = A060460 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12375753669514296201.correct : P12375753669514296201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060460] [A060460.P12375753669514296201.f1, A060460.P12375753669514296201.a, A060460.P1071313539857256782.a] [A005054, A005054.P4823834915544348338.a]

end A060460

/-! ## A060460.P15440850637444942409

`Δ[∑[n]+2*A003463(n)]`
-/

namespace A060460.P15440850637444942409
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) + 2 * A003463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060460.P15440850637444942409

namespace A060460

/-- `Δ[∑[n]+2*A003463(n)]` -/
def P15440850637444942409.Spec : Prop :=
  ∀ n, P15440850637444942409.a n = A060460 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15440850637444942409.correct : P15440850637444942409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060460] [A060460.P15440850637444942409.f2, A060460.P15440850637444942409.f1, A060460.P15440850637444942409.a, A060460.P1071313539857256782.a] [A003463, A003463.P9179413395597355560.a]

end A060460

/-! ## A060460.P14127858513585201258

`(A308807(n+1)+n+1)/2`
-/

namespace A060460.P14127858513585201258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A308807 (n + 1) + (n + 1 : ℤ) : ℚ) / 2

end

end A060460.P14127858513585201258

namespace A060460

/-- `(A308807(n+1)+n+1)/2` -/
def P14127858513585201258.Spec : Prop :=
  ∀ n, P14127858513585201258.a n = (A060460 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14127858513585201258.correct : P14127858513585201258.Spec := by
  intro n
  simp only [A060460, Nat.add_sub_cancel, A060460.P14127858513585201258.a, A060460.P1071313539857256782.a, A308807, A308807.P224880946425158223.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060460

/-! ## A060460.P14604812101697185791

`Δ[(A027689(n)+A000351(n))/2]`
-/

namespace A060460.P14604812101697185791
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027689 n + A000351 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060460.P14604812101697185791

namespace A060460

/-- `Δ[(A027689(n)+A000351(n))/2]` -/
def P14604812101697185791.Spec : Prop :=
  ∀ n, P14604812101697185791.a n = (A060460 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14604812101697185791.correct : P14604812101697185791.Spec := by
  intro n
  simp only [A060460, Nat.add_sub_cancel, A060460.P14604812101697185791.f1, A060460.P14604812101697185791.a, A060460.P1071313539857256782.a, A000351, A000351.P3157381177678935815.a, A027689, A027689.P1842390006618827741.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060460

/-! ## A060460.P16373740548490579196

`Δ[A121177(n+1)+sqrt(A000537(n))]`
-/

namespace A060460.P16373740548490579196
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A121177 (n + 1) : ℝ) + Real.sqrt (A000537 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060460.P16373740548490579196

namespace A060460

/-- `Δ[A121177(n+1)+sqrt(A000537(n))]` -/
def P16373740548490579196.Spec : Prop :=
  ∀ n, P16373740548490579196.a n = (A060460 (n + 1) : ℝ)

end A060460

/-! ## A060460.P13940016287939797262

`abs(1-A034474(n)-A034474(n)-n)`
-/

namespace A060460.P13940016287939797262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A034474 n - A034474 n - (n : ℤ)|

end

end A060460.P13940016287939797262

namespace A060460

/-- `abs(1-A034474(n)-A034474(n)-n)` -/
def P13940016287939797262.Spec : Prop :=
  ∀ n, P13940016287939797262.a n = A060460 (n + 1)

end A060460

/-!
# A060461: Numbers k such that 6*k-1 and 6*k+1 are twin composites.

The programs for A060461, the canonical program `A060461.P4460280384859253475` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060461 has offset 1).

The definition of A060461 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A259826, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060461.P10668685570056437129

`A259826(n+1)/6`
-/

namespace A060461.P10668685570056437129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259826 (n + 1) : ℚ) / 6

end

end A060461.P10668685570056437129

namespace A060461

/-- `A259826(n+1)/6` -/
def P10668685570056437129.Spec : Prop :=
  ∀ n, P10668685570056437129.a n = (A060461 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10668685570056437129.correct : P10668685570056437129.Spec := by
  intro n
  simp only [A060461, Nat.add_sub_cancel, A060461.P10668685570056437129.a, A060461.P4460280384859253475.f1, A060461.P4460280384859253475.f2, A060461.P4460280384859253475.a, A161996, A161996.P3418427153135750794.f1, A161996.P3418427153135750794.a, A259826, A259826.P6433926168437489858.a, A000045, A000045.P11838749114346432762.a, A100637, A100637.P13819822131188342482.a, A075743, A075743.P8124416718606607743.a, A007310, A007310.P9946423629536973135.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060461

/-! ## A060461.P12475843909356108725

`A120382(1+n)/2`
-/

namespace A060461.P12475843909356108725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120382 (1 + n) : ℚ) / 2

end

end A060461.P12475843909356108725

namespace A060461

/-- `A120382(1+n)/2` -/
def P12475843909356108725.Spec : Prop :=
  ∀ n, P12475843909356108725.a n = (A060461 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12475843909356108725.correct : P12475843909356108725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060461] [A060461.P12475843909356108725.a, A060461.P4460280384859253475.f1, A060461.P4460280384859253475.f2, A060461.P4460280384859253475.a] [A120382, A120382.P11282506073447857493.a, A161996, A161996.P3418427153135750794.f1, A161996.P3418427153135750794.a, A000045, A000045.P11838749114346432762.a, A100637, A100637.P13819822131188342482.a, A075743, A075743.P8124416718606607743.a, A007310, A007310.P9946423629536973135.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A060461

/-! ## A060461.P4460280384859253475

`lt[A161996(1+n), 1]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060461

/-- `lt[A161996(1+n), 1]+1` -/
def P4460280384859253475.Spec : Prop :=
  ∀ n, (P4460280384859253475.a n : ℤ) = A060461 (n + 1)

theorem P4460280384859253475.correct : P4460280384859253475.Spec := by
  intro n
  simp only [A060461, Nat.add_sub_cancel]

end A060461

/-! ## A060461.P5001958583963252169

`A171696(2+n)`
-/

namespace A060461.P5001958583963252169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171696 (2 + n)

end

end A060461.P5001958583963252169

namespace A060461

/-- `A171696(2+n)` -/
def P5001958583963252169.Spec : Prop :=
  ∀ n, P5001958583963252169.a n = A060461 (n + 1)

end A060461

/-! ## A060461.P11136921604351450580

`comp[floor(A028815(n)/6)]`
-/

namespace A060461.P11136921604351450580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028815 n : ℚ) / 6⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060461.P11136921604351450580

namespace A060461

/-- `comp[floor(A028815(n)/6)]` -/
def P11136921604351450580.Spec : Prop :=
  ∀ n, (P11136921604351450580.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P13486384307870677336

`∩[A046953(n+1), A046954(n+1)]`
-/

namespace A060461.P13486384307870677336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046954 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060461.P13486384307870677336

namespace A060461

/-- `∩[A046953(n+1), A046954(n+1)]` -/
def P13486384307870677336.Spec : Prop :=
  ∀ n, (P13486384307870677336.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P8863777834139014790

`lt[5, A020481(3*n+2)]`
-/

namespace A060461.P8863777834139014790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020481 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060461.P8863777834139014790

namespace A060461

/-- `lt[5, A020481(3*n+2)]` -/
def P8863777834139014790.Spec : Prop :=
  ∀ n, (P8863777834139014790.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P7039944207951628092

`A174221(A120382(n+1))`
-/

namespace A060461.P7039944207951628092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174221 (A120382 (n + 1)).toNat

end

end A060461.P7039944207951628092

namespace A060461

/-- `A174221(A120382(n+1))` -/
def P7039944207951628092.Spec : Prop :=
  ∀ n, P7039944207951628092.a n = A060461 (n + 1)

end A060461

/-! ## A060461.P6483169976851085190

`A001281(A120382(n+1))`
-/

namespace A060461.P6483169976851085190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A120382 (n + 1)).toNat

end

end A060461.P6483169976851085190

namespace A060461

/-- `A001281(A120382(n+1))` -/
def P6483169976851085190.Spec : Prop :=
  ∀ n, P6483169976851085190.a n = A060461 (n + 1)

end A060461

/-! ## A060461.P2401101321840083842

`lt[5, A049653(3*n+2)]`
-/

namespace A060461.P2401101321840083842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049653 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060461.P2401101321840083842

namespace A060461

/-- `lt[5, A049653(3*n+2)]` -/
def P2401101321840083842.Spec : Prop :=
  ∀ n, (P2401101321840083842.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P4216696413563357866

`eq[A001031(3*n+1), A171611(3*n+1)]`
-/

namespace A060461.P4216696413563357866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001031 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171611 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060461.P4216696413563357866

namespace A060461

/-- `eq[A001031(3*n+1), A171611(3*n+1)]` -/
def P4216696413563357866.Spec : Prop :=
  ∀ n, (P4216696413563357866.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P10957171169967217161

`lt[2, A051699(6*n)]`
-/

namespace A060461.P10957171169967217161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (6 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060461.P10957171169967217161

namespace A060461

/-- `lt[2, A051699(6*n)]` -/
def P10957171169967217161.Spec : Prop :=
  ∀ n, (P10957171169967217161.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P141157324474965704

`lt[2, A051700(6*n)]`
-/

namespace A060461.P141157324474965704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051700 (6 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060461.P141157324474965704

namespace A060461

/-- `lt[2, A051700(6*n)]` -/
def P141157324474965704.Spec : Prop :=
  ∀ n, (P141157324474965704.a n : ℤ) = A060461 (n + 1)

end A060461

/-! ## A060461.P15883806539061738827

`A008615(A259826(n+1))`
-/

namespace A060461.P15883806539061738827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A259826 (n + 1)).toNat

end

end A060461.P15883806539061738827

namespace A060461

/-- `A008615(A259826(n+1))` -/
def P15883806539061738827.Spec : Prop :=
  ∀ n, P15883806539061738827.a n = A060461 (n + 1)

end A060461

/-! ## A060461.P13881109734356998954

`lt[A093074(A004277(3*n)), A004277(n)]`
-/

namespace A060461.P13881109734356998954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (A004277 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A060461.P13881109734356998954

namespace A060461

/-- `lt[A093074(A004277(3*n)), A004277(n)]` -/
def P13881109734356998954.Spec : Prop :=
  ∀ n, (P13881109734356998954.a n : ℤ) = A060461 (n + 1)

end A060461

/-!
# A060462: Integers k such that k! is divisible by k*(k+1)/2.

The programs for A060462, the canonical program `A060462.P1796479077200654701` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060462 has offset 1).

The definition of A060462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060462.P6254171875976651945

`comp[2*lt[∑{e}[2*n+1, #], 2]]`
-/

namespace A060462.P6254171875976651945
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f2 j < f4 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A060462.P6254171875976651945

namespace A060462

/-- `comp[2*lt[∑{e}[2*n+1, #], 2]]` -/
def P6254171875976651945.Spec : Prop :=
  ∀ n, (P6254171875976651945.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P3179698897768543613

`comp[record[or(1, ∑{p}[2*n+1, #])]-1]`
-/

namespace A060462.P3179698897768543613
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ p ∈ Nat.primeFactors (f3 n), p)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060462.P3179698897768543613

namespace A060462

/-- `comp[record[or(1, ∑{p}[2*n+1, #])]-1]` -/
def P3179698897768543613.Spec : Prop :=
  ∀ n, (P3179698897768543613.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P16885745686758417590

`∪[2*lt[1, ∑{e}[2*n+1, #]], record[n^(n%2)]]`
-/

namespace A060462.P16885745686758417590
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2)

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f6 (SequenceMachineLib.nth (fun j => ∀ l < j, f6 l < f6 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f5 j = x) n

end

end A060462.P16885745686758417590

namespace A060462

/-- `∪[2*lt[1, ∑{e}[2*n+1, #]], record[n^(n%2)]]` -/
def P16885745686758417590.Spec : Prop :=
  ∀ n, (P16885745686758417590.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P10661186906586933481

`lt[A106475(n), 1]`
-/

namespace A060462.P10661186906586933481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106475 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A060462.P10661186906586933481

namespace A060462

/-- `lt[A106475(n), 1]` -/
def P10661186906586933481.Spec : Prop :=
  ∀ n, (P10661186906586933481.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P2129967357082514432

`lt[0, A085341(n+1)]`
-/

namespace A060462.P2129967357082514432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085341 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P2129967357082514432

namespace A060462

/-- `lt[0, A085341(n+1)]` -/
def P2129967357082514432.Spec : Prop :=
  ∀ n, (P2129967357082514432.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P10317212710187998400

`lt[0, A318889(n+1)]`
-/

namespace A060462.P10317212710187998400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318889 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P10317212710187998400

namespace A060462

/-- `lt[0, A318889(n+1)]` -/
def P10317212710187998400.Spec : Prop :=
  ∀ n, (P10317212710187998400.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P2810077775961086268

`lt[0, A325960(n+1)]`
-/

namespace A060462.P2810077775961086268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325960 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P2810077775961086268

namespace A060462

/-- `lt[0, A325960(n+1)]` -/
def P2810077775961086268.Spec : Prop :=
  ∀ n, (P2810077775961086268.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P11776541567270418423

`lt[0, A325972(n+1)]`
-/

namespace A060462.P11776541567270418423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P11776541567270418423

namespace A060462

/-- `lt[0, A325972(n+1)]` -/
def P11776541567270418423.Spec : Prop :=
  ∀ n, (P11776541567270418423.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P7521245988771101659

`lt[1, A026100(n+1)]`
-/

namespace A060462.P7521245988771101659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026100 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P7521245988771101659

namespace A060462

/-- `lt[1, A026100(n+1)]` -/
def P7521245988771101659.Spec : Prop :=
  ∀ n, (P7521245988771101659.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P16653337657940369701

`lt[1, A325961(n+1)]`
-/

namespace A060462.P16653337657940369701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325961 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P16653337657940369701

namespace A060462

/-- `lt[1, A325961(n+1)]` -/
def P16653337657940369701.Spec : Prop :=
  ∀ n, (P16653337657940369701.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P14696996410618723421

`lt[1, A340273(n+1)]`
-/

namespace A060462.P14696996410618723421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340273 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P14696996410618723421

namespace A060462

/-- `lt[1, A340273(n+1)]` -/
def P14696996410618723421.Spec : Prop :=
  ∀ n, (P14696996410618723421.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P3379519854680942839

`lt[2, A334662(n+1)]`
-/

namespace A060462.P3379519854680942839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334662 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P3379519854680942839

namespace A060462

/-- `lt[2, A334662(n+1)]` -/
def P3379519854680942839.Spec : Prop :=
  ∀ n, (P3379519854680942839.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P1796479077200654701

`lt[2, A349213(n+1)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A060462

/-- `lt[2, A349213(n+1)]` -/
def P1796479077200654701.Spec : Prop :=
  ∀ n, (P1796479077200654701.a n : ℤ) = A060462 (n + 1)

theorem P1796479077200654701.correct : P1796479077200654701.Spec := by
  intro n
  simp only [A060462, Nat.add_sub_cancel]

end A060462

/-! ## A060462.P16376754250398906317

`lt[2, A349322(n+1)]`
-/

namespace A060462.P16376754250398906317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P16376754250398906317

namespace A060462

/-- `lt[2, A349322(n+1)]` -/
def P16376754250398906317.Spec : Prop :=
  ∀ n, (P16376754250398906317.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P15866045835578268464

`lt[2, A349693(n+1)]`
-/

namespace A060462.P15866045835578268464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349693 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060462.P15866045835578268464

namespace A060462

/-- `lt[2, A349693(n+1)]` -/
def P15866045835578268464.Spec : Prop :=
  ∀ n, (P15866045835578268464.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P9254281665348386600

`lt[A319997(n+1), n]`
-/

namespace A060462.P9254281665348386600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319997 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A060462.P9254281665348386600

namespace A060462

/-- `lt[A319997(n+1), n]` -/
def P9254281665348386600.Spec : Prop :=
  ∀ n, (P9254281665348386600.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P18300190118527722853

`comp[A040976(n+2)]+1`
-/

namespace A060462.P18300190118527722853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060462.P18300190118527722853

namespace A060462

/-- `comp[A040976(n+2)]+1` -/
def P18300190118527722853.Spec : Prop :=
  ∀ n, (P18300190118527722853.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P14312714826396493082

`fp[A305800(n+1)-1]`
-/

namespace A060462.P14312714826396493082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A060462.P14312714826396493082

namespace A060462

/-- `fp[A305800(n+1)-1]` -/
def P14312714826396493082.Spec : Prop :=
  ∀ n, (P14312714826396493082.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P1987039352662094092

`lt[atan(n), A001222(n+1)]`
-/

namespace A060462.P1987039352662094092
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A060462.P1987039352662094092

namespace A060462

/-- `lt[atan(n), A001222(n+1)]` -/
def P1987039352662094092.Spec : Prop :=
  ∀ n, (P1987039352662094092.a n : ℤ) = A060462 (n + 1)

end A060462

/-! ## A060462.P8787099206709712972

`abs(1-comp[A006530(n+1)])`
-/

namespace A060462.P8787099206709712972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)|

end

end A060462.P8787099206709712972

namespace A060462

/-- `abs(1-comp[A006530(n+1)])` -/
def P8787099206709712972.Spec : Prop :=
  ∀ n, P8787099206709712972.a n = A060462 (n + 1)

end A060462

/-!
# A060463: Number of open positions in the game Fair Share and Varied Pairs starting with n tokens.

The programs for A060463, there is no canonical definition to state claims against.
-/

/-! ## A060463.P10647076591960922266

`C(and(n, n-1), A145540(2*n+1))`
-/

namespace A060463.P10647076591960922266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat (A145540 (2 * n + 1)).toNat

end

end A060463.P10647076591960922266

/-! ## A060463.P9388210363851366005

`A004247(A224937(∑[n]))`
-/

namespace A060463.P9388210363851366005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 (A224937 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A060463.P9388210363851366005

/-! ## A060463.P7663975372329056242

`A321800(A028697(n))+1`
-/

namespace A060463.P7663975372329056242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 (A028697 n).toNat + 1

end

end A060463.P7663975372329056242

/-! ## A060463.P13020410956207246797

`A321800(A093041(n))+1`
-/

namespace A060463.P13020410956207246797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 (A093041 n).toNat + 1

end

end A060463.P13020410956207246797

/-! ## A060463.P12548949272084894124

`∑{e}[A185293(n), A075875(#)]`
-/

namespace A060463.P12548949272084894124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A075875 (Nat.factorization (f1 n).natAbs p)

end

end A060463.P12548949272084894124

/-!
# A060464: Numbers that are not congruent to 4 or 5 mod 9.

The programs for A060464, the canonical program `A060464.P1238324434526818081` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060464 has offset 1).

The definition of A060464 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060464.P1238324434526818081

`a(n-7)+9` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=6, a(5)=7, a(6)=8`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060464

/-- `a(n-7)+9` -/
def P1238324434526818081.Spec : Prop :=
  ∀ n, (P1238324434526818081.a n : ℤ) = A060464 (n + 1)

theorem P1238324434526818081.correct : P1238324434526818081.Spec := by
  intro n
  simp only [A060464, Nat.add_sub_cancel]

end A060464

/-! ## A060464.P5548063119981855380

`ogf((x+x^2+x^3+3x^4+x^5+x^6+x^7)/(1-x-x^7+x^8))`
-/

namespace A060464.P5548063119981855380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, 0, 0, -1, 1] n

end

end A060464.P5548063119981855380

namespace A060464

/-- `ogf((x+x^2+x^3+3x^4+x^5+x^6+x^7)/(1-x-x^7+x^8))` -/
def P5548063119981855380.Spec : Prop :=
  ∀ n, P5548063119981855380.a n = A060464 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5548063119981855380.correct : P5548063119981855380.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060464, Nat.add_sub_cancel, A060464.P5548063119981855380.a, A060464.P1238324434526818081.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060464

/-! ## A060464.P4338850965059774246

`2*round(n/7)+n`
-/

namespace A060464.P4338850965059774246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway ((n : ℚ) / 7) + (n : ℤ)

end

end A060464.P4338850965059774246

namespace A060464

/-- `2*round(n/7)+n` -/
def P4338850965059774246.Spec : Prop :=
  ∀ n, P4338850965059774246.a n = A060464 (n + 1)

end A060464

/-! ## A060464.P7917175456859067466

`comp[a(n-2)+9]` with `a(0)=4, a(1)=5`
-/

namespace A060464.P7917175456859067466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5] fun n f1 =>
  f1 (n - 2) + 9

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A060464.P7917175456859067466

namespace A060464

/-- `comp[a(n-2)+9]` -/
def P7917175456859067466.Spec : Prop :=
  ∀ n, (P7917175456859067466.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P7585886593545171214

`comp[9*n-a(n-1)]` with `a(0)=5`
-/

namespace A060464.P7585886593545171214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  (9 * n : ℤ) - f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P7585886593545171214

namespace A060464

/-- `comp[9*n-a(n-1)]` -/
def P7585886593545171214.Spec : Prop :=
  ∀ n, (P7585886593545171214.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P17547071707052029246

`comp[∑[runs[val(2*n+1, 9)]]]`
-/

namespace A060464.P17547071707052029246
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * n + 1) 9

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A060464.P17547071707052029246

namespace A060464

/-- `comp[∑[runs[val(2*n+1, 9)]]]` -/
def P17547071707052029246.Spec : Prop :=
  ∀ n, (P17547071707052029246.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P5042095432304436394

`lt[val((4*n)²²+2, 3), 2]`
-/

namespace A060464.P5042095432304436394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (((4 * n) ^ 2) ^ 2 + 2) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A060464.P5042095432304436394

namespace A060464

/-- `lt[val((4*n)²²+2, 3), 2]` -/
def P5042095432304436394.Spec : Prop :=
  ∀ n, (P5042095432304436394.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P12786789415514845986

`lt[(3-dr(3-n))*(n-3), 1]`
-/

namespace A060464.P12786789415514845986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (SequenceMachineLib.digitalRoot (3 - (n : ℤ)) : ℤ)) * ((n : ℤ) - 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A060464.P12786789415514845986

namespace A060464

/-- `lt[(3-dr(3-n))*(n-3), 1]` -/
def P12786789415514845986.Spec : Prop :=
  ∀ n, (P12786789415514845986.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P854841451381903956

`lt[(n-2)^(3-dr(3-n)), 2]`
-/

namespace A060464.P854841451381903956
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) ^ (3 - (SequenceMachineLib.digitalRoot (3 - (n : ℤ)) : ℤ) : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A060464.P854841451381903956

namespace A060464

/-- `lt[(n-2)^(3-dr(3-n)), 2]` -/
def P854841451381903956.Spec : Prop :=
  ∀ n, (P854841451381903956.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P5271502479911188683

`lt[n², (n+1)^dr((2*n)²)]`
-/

namespace A060464.P5271502479911188683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ SequenceMachineLib.digitalRoot ((2 * n) ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A060464.P5271502479911188683

namespace A060464

/-- `lt[n², (n+1)^dr((2*n)²)]` -/
def P5271502479911188683.Spec : Prop :=
  ∀ n, (P5271502479911188683.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P17908371898132384905

`lt[2*n, (n+1)*dr((2*n)²)!]`
-/

namespace A060464.P17908371898132384905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.factorial (SequenceMachineLib.digitalRoot ((2 * n) ^ 2 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A060464.P17908371898132384905

namespace A060464

/-- `lt[2*n, (n+1)*dr((2*n)²)!]` -/
def P17908371898132384905.Spec : Prop :=
  ∀ n, (P17908371898132384905.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P13074572489842321418

`sqrt(A117676(n))`
-/

namespace A060464.P13074572489842321418
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A117676 n : ℝ)

end

end A060464.P13074572489842321418

namespace A060464

/-- `sqrt(A117676(n))` -/
def P13074572489842321418.Spec : Prop :=
  ∀ n, P13074572489842321418.a n = (A060464 (n + 1) : ℝ)

end A060464

/-! ## A060464.P6978848552486926569

`comp[∑[A040019(n)]]`
-/

namespace A060464.P6978848552486926569
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040019 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P6978848552486926569

namespace A060464

/-- `comp[∑[A040019(n)]]` -/
def P6978848552486926569.Spec : Prop :=
  ∀ n, (P6978848552486926569.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P14636411364729202094

`comp[A156638(n+1)]`
-/

namespace A060464.P14636411364729202094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P14636411364729202094

namespace A060464

/-- `comp[A156638(n+1)]` -/
def P14636411364729202094.Spec : Prop :=
  ∀ n, (P14636411364729202094.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P12224595364037506961

`comp[A274406(n+1)-4]`
-/

namespace A060464.P12224595364037506961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274406 (n + 1) - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P12224595364037506961

namespace A060464

/-- `comp[A274406(n+1)-4]` -/
def P12224595364037506961.Spec : Prop :=
  ∀ n, (P12224595364037506961.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P16504519634672823359

`comp[A168373(n+1)+n]`
-/

namespace A060464.P16504519634672823359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168373 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P16504519634672823359

namespace A060464

/-- `comp[A168373(n+1)+n]` -/
def P16504519634672823359.Spec : Prop :=
  ∀ n, (P16504519634672823359.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P1680000064517031932

`comp[A106387(n+1)-n]`
-/

namespace A060464.P1680000064517031932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106387 (n + 1) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P1680000064517031932

namespace A060464

/-- `comp[A106387(n+1)-n]` -/
def P1680000064517031932.Spec : Prop :=
  ∀ n, (P1680000064517031932.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P10571985684535415908

`comp[A168198(3*n+1)-5]`
-/

namespace A060464.P10571985684535415908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168198 (3 * n + 1) - 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P10571985684535415908

namespace A060464

/-- `comp[A168198(3*n+1)-5]` -/
def P10571985684535415908.Spec : Prop :=
  ∀ n, (P10571985684535415908.a n : ℤ) = A060464 (n + 1)

end A060464

/-! ## A060464.P4955926730579397817

`comp[A168376(n+1)+1+n]`
-/

namespace A060464.P4955926730579397817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168376 (n + 1) + 1 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060464.P4955926730579397817

namespace A060464

/-- `comp[A168376(n+1)+1+n]` -/
def P4955926730579397817.Spec : Prop :=
  ∀ n, (P4955926730579397817.a n : ℤ) = A060464 (n + 1)

end A060464

/-!
# A060468: Number of fair distributions (equal sum) of the integers {1,..,4n} between A and B = number of solutions to the equation {+-1 +-2 +- 3 ... +-4*n = 0}.

The programs for A060468, there is no canonical definition to state claims against.
-/

/-! ## A060468.P11303371283190384048

`A025591(4*n)`
-/

namespace A060468.P11303371283190384048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025591 (4 * n)

end

end A060468.P11303371283190384048

/-! ## A060468.P15520660685158836137

`A063865(4*n)`
-/

namespace A060468.P15520660685158836137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063865 (4 * n)

end

end A060468.P15520660685158836137

/-! ## A060468.P15147344730826844087

`A063867(4*n)`
-/

namespace A060468.P15147344730826844087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063867 (4 * n)

end

end A060468.P15147344730826844087

/-! ## A060468.P6141264710389674625

`record[A063865(n+n)]`
-/

namespace A060468.P6141264710389674625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063865 (n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060468.P6141264710389674625

/-! ## A060468.P15195203822610446114

`record[gcd(A063865(n), n%2)]`
-/

namespace A060468.P15195203822610446114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A063865 n) ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060468.P15195203822610446114

/-! ## A060468.P15237090796936167297

`lcm(2, n^C(2, a(n-1)))*A060005(n)` with `a(0)=1`
-/

namespace A060468.P15237090796936167297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.lcm 2 (n ^ Nat.choose 2 (a (n - 1)).toNat) : ℤ) * A060005 n

end

end A060468.P15237090796936167297

/-! ## A060468.P3152538238961908786

`record[A025591(A022998(n))]`
-/

namespace A060468.P3152538238961908786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025591 (A022998 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060468.P3152538238961908786

/-!
# A060469: Smallest positive a(n) such that number of solutions to a(n) = a(j)+a(k) j<k<n is one or less.

The programs for A060469, the canonical program `A060469.P3569569485796609450` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060469 has offset 1).

The definition of A060469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060469.P3569569485796609450

`ogf((1+x+x^2+x^3+x^4+x^5+2x^6+x^7+x^8+2x^10)/(1-x-x^4+x^5))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060469

/-- `ogf((1+x+x^2+x^3+x^4+x^5+2x^6+x^7+x^8+2x^10)/(1-x-x^4+x^5))` -/
def P3569569485796609450.Spec : Prop :=
  ∀ n, P3569569485796609450.a n = A060469 (n + 1)

theorem P3569569485796609450.correct : P3569569485796609450.Spec := by
  intro n
  simp only [A060469, Nat.add_sub_cancel]

end A060469

/-! ## A060469.P9033076528847411401

`∪[A003662(1+n), A038874(n+1)]`
-/

namespace A060469.P9033076528847411401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003662 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060469.P9033076528847411401

namespace A060469

/-- `∪[A003662(1+n), A038874(n+1)]` -/
def P9033076528847411401.Spec : Prop :=
  ∀ n, (P9033076528847411401.a n : ℤ) = A060469 (n + 1)

end A060469

/-! ## A060469.P2033137516248070510

`∪[A003662(n+1), A056899(n+1)]`
-/

namespace A060469.P2033137516248070510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060469.P2033137516248070510

namespace A060469

/-- `∪[A003662(n+1), A056899(n+1)]` -/
def P2033137516248070510.Spec : Prop :=
  ∀ n, (P2033137516248070510.a n : ℤ) = A060469 (n + 1)

end A060469

/-! ## A060469.P8050818011027516285

`∪[A003662(n+1), A057838(n+1)]`
-/

namespace A060469.P8050818011027516285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060469.P8050818011027516285

namespace A060469

/-- `∪[A003662(n+1), A057838(n+1)]` -/
def P8050818011027516285.Spec : Prop :=
  ∀ n, (P8050818011027516285.a n : ℤ) = A060469 (n + 1)

end A060469

/-! ## A060469.P7512999063193978542

`∪[A003662(n+1), A042365(A081028(n+1))]`
-/

namespace A060469.P7512999063193978542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042365 (A081028 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060469.P7512999063193978542

namespace A060469

/-- `∪[A003662(n+1), A042365(A081028(n+1))]` -/
def P7512999063193978542.Spec : Prop :=
  ∀ n, (P7512999063193978542.a n : ℤ) = A060469 (n + 1)

end A060469

/-!
# A060470: Smallest positive a(n) such that number of solutions to a(n)=a(j)+a(k) j<k<n is two or less.

The programs for A060470, the canonical program `A060470.P3159574697600079989` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060470 has offset 1).

The definition of A060470 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060470.P3159574697600079989

`ogf((1+x+x^2+x^6+x^7+x^8+x^9+2x^12)/(1-x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060470

/-- `ogf((1+x+x^2+x^6+x^7+x^8+x^9+2x^12)/(1-x-x^3+x^4))` -/
def P3159574697600079989.Spec : Prop :=
  ∀ n, P3159574697600079989.a n = A060470 (n + 1)

theorem P3159574697600079989.correct : P3159574697600079989.Spec := by
  intro n
  simp only [A060470, Nat.add_sub_cancel]

end A060470

/-! ## A060470.P16697249319154634868

`∪[A003663(n+1), A292125(n+1)]`
-/

namespace A060470.P16697249319154634868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060470.P16697249319154634868

namespace A060470

/-- `∪[A003663(n+1), A292125(n+1)]` -/
def P16697249319154634868.Spec : Prop :=
  ∀ n, (P16697249319154634868.a n : ℤ) = A060470 (n + 1)

end A060470

/-! ## A060470.P6007349476549174230

`∪[A003663(n+1), A330928(n+1)]`
-/

namespace A060470.P6007349476549174230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330928 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060470.P6007349476549174230

namespace A060470

/-- `∪[A003663(n+1), A330928(n+1)]` -/
def P6007349476549174230.Spec : Prop :=
  ∀ n, (P6007349476549174230.a n : ℤ) = A060470 (n + 1)

end A060470

/-! ## A060470.P1659758848143691985

`∪[A003663(n+1), A330929(n+1)]`
-/

namespace A060470.P1659758848143691985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060470.P1659758848143691985

namespace A060470

/-- `∪[A003663(n+1), A330929(n+1)]` -/
def P1659758848143691985.Spec : Prop :=
  ∀ n, (P1659758848143691985.a n : ℤ) = A060470 (n + 1)

end A060470

/-! ## A060470.P6316785170513710268

`∪[A003663(n+1), A331561(n+1)]`
-/

namespace A060470.P6316785170513710268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060470.P6316785170513710268

namespace A060470

/-- `∪[A003663(n+1), A331561(n+1)]` -/
def P6316785170513710268.Spec : Prop :=
  ∀ n, (P6316785170513710268.a n : ℤ) = A060470 (n + 1)

end A060470

/-! ## A060470.P9925789673621268066

`∪[A003663(n+1), A377272(n+1)]`
-/

namespace A060470.P9925789673621268066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060470.P9925789673621268066

namespace A060470

/-- `∪[A003663(n+1), A377272(n+1)]` -/
def P9925789673621268066.Spec : Prop :=
  ∀ n, (P9925789673621268066.a n : ℤ) = A060470 (n + 1)

end A060470

/-!
# A060471: Smallest positive a(n) such that number of solutions to a(n)=a(j)+a(k) j<k<n is three or less.

The programs for A060471, the canonical program `A060471.P16105705706022092740` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060471 has offset 1).

The definition of A060471 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060471.P16105705706022092740

`ogf((1+x+x^2+x^3+x^8+x^9+x^10+x^11+x^12+2x^16)/(1-x-x^4+x^5))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060471

/-- `ogf((1+x+x^2+x^3+x^8+x^9+x^10+x^11+x^12+2x^16)/(1-x-x^4+x^5))` -/
def P16105705706022092740.Spec : Prop :=
  ∀ n, P16105705706022092740.a n = A060471 (n + 1)

theorem P16105705706022092740.correct : P16105705706022092740.Spec := by
  intro n
  simp only [A060471, Nat.add_sub_cancel]

end A060471

/-! ## A060471.P6256995497051755427

`lt[A222438(∑[6*n-5]+11), n*(9*n-6)]`
-/

namespace A060471.P6256995497051755427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n : ℤ) - 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222438 (∑ j ∈ Finset.range (n + 1), f2 j + 11).toNat

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((9 * n : ℤ) - 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A060471.P6256995497051755427

namespace A060471

/-- `lt[A222438(∑[6*n-5]+11), n*(9*n-6)]` -/
def P6256995497051755427.Spec : Prop :=
  ∀ n, (P6256995497051755427.a n : ℤ) = A060471 (n + 1)

end A060471

/-! ## A060471.P16491486215966233644

`∩[A033060(n+1), A243903(n+1)]`
-/

namespace A060471.P16491486215966233644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033060 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060471.P16491486215966233644

namespace A060471

/-- `∩[A033060(n+1), A243903(n+1)]` -/
def P16491486215966233644.Spec : Prop :=
  ∀ n, (P16491486215966233644.a n : ℤ) = A060471 (n + 1)

end A060471

/-! ## A060471.P3212794706626313436

`A033060(∑[val(A002958(n+1), 7)+1])`
-/

namespace A060471.P3212794706626313436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002958 (n + 1)).toNat 7 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033060 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060471.P3212794706626313436

namespace A060471

/-- `A033060(∑[val(A002958(n+1), 7)+1])` -/
def P3212794706626313436.Spec : Prop :=
  ∀ n, P3212794706626313436.a n = A060471 (n + 1)

end A060471

/-! ## A060471.P18304855277562151232

`∑[A020639(A185316(A027188(n)))]`
-/

namespace A060471.P18304855277562151232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A185316 (A027188 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060471.P18304855277562151232

namespace A060471

/-- `∑[A020639(A185316(A027188(n)))]` -/
def P18304855277562151232.Spec : Prop :=
  ∀ n, P18304855277562151232.a n = A060471 (n + 1)

end A060471

/-!
# A060472: Smallest positive a(n) such that the number of solutions to a(n)=a(j)+a(k), j<k<n is four or less.

The programs for A060472, there is no canonical definition to state claims against.
-/

/-! ## A060472.P604386300607092658

`A119823(lt[A284731(n+2), A268448(n+1)])`
-/

namespace A060472.P604386300607092658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284731 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119823 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A060472.P604386300607092658

/-! ## A060472.P14766264495630443169

`∑[A353849(∑[A239241(n)])]`
-/

namespace A060472.P14766264495630443169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239241 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353849 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060472.P14766264495630443169

/-! ## A060472.P16168241956244895270

`∑[A337198(A111242(n+1))]`
-/

namespace A060472.P16168241956244895270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337198 (A111242 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060472.P16168241956244895270

/-! ## A060472.P7810837032001561458

`∑[A000005(A250267(n+1)^floor(n/10))]`
-/

namespace A060472.P7810837032001561458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A250267 (n + 1) : ℚ) ^ (⌊(n : ℚ) / 10⌋ : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060472.P7810837032001561458

/-!
# A060473: a(n) = numerator of phi(n)/(n+1), where phi(n) is Euler's phi, A000010.

The programs for A060473, the canonical program `A060473.P10331882386203944157` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060473 has offset 1).

The definition of A060473 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060473.P5483150629406185172

`lcm(n+2, Δ[A002088(n)])/(n+2)`
-/

namespace A060473.P5483150629406185172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 2 : ℤ) (f1 (n + 1) - f1 n) : ℚ) / (n + 2 : ℚ)

end

end A060473.P5483150629406185172

namespace A060473

/-- `lcm(n+2, Δ[A002088(n)])/(n+2)` -/
def P5483150629406185172.Spec : Prop :=
  ∀ n, P5483150629406185172.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P5141647501135650481

`A000010(1+n)/A058656(n+1)`
-/

namespace A060473.P5141647501135650481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (1 + n) : ℚ) / (A058656 (n + 1) : ℚ)

end

end A060473.P5141647501135650481

namespace A060473

/-- `A000010(1+n)/A058656(n+1)` -/
def P5141647501135650481.Spec : Prop :=
  ∀ n, P5141647501135650481.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P15505441637647844997

`Δ[A002088(n)]/gcd(n+2, A023900(n+1))`
-/

namespace A060473.P15505441637647844997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (Int.gcd (n + 2 : ℤ) (A023900 (n + 1)) : ℚ)

end

end A060473.P15505441637647844997

namespace A060473

/-- `Δ[A002088(n)]/gcd(n+2, A023900(n+1))` -/
def P15505441637647844997.Spec : Prop :=
  ∀ n, P15505441637647844997.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P13738780095900907931

`A000010(n+1)/gcd(A000010(n+1), A057544(n))`
-/

namespace A060473.P13738780095900907931
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (Int.gcd (A000010 (n + 1)) (A057544 n) : ℚ)

end

end A060473.P13738780095900907931

namespace A060473

/-- `A000010(n+1)/gcd(A000010(n+1), A057544(n))` -/
def P13738780095900907931.Spec : Prop :=
  ∀ n, P13738780095900907931.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P10331882386203944157

`lcm(A000217(n+1), A023896(n+1))/A000217(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060473

/-- `lcm(A000217(n+1), A023896(n+1))/A000217(n+1)` -/
def P10331882386203944157.Spec : Prop :=
  ∀ n, P10331882386203944157.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P6841689202721501793

`lcm(A005843(n+2), A140434(n+1))/A005843(n+2)`
-/

namespace A060473.P6841689202721501793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A005843 (n + 2)) (A140434 (n + 1)) : ℚ) / (A005843 (n + 2) : ℚ)

end

end A060473.P6841689202721501793

namespace A060473

/-- `lcm(A005843(n+2), A140434(n+1))/A005843(n+2)` -/
def P6841689202721501793.Spec : Prop :=
  ∀ n, P6841689202721501793.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P10826983519954552427

`A023022(2*(n+1))/gcd(A023022(2*(n+1)), A026741(n+2))`
-/

namespace A060473.P10826983519954552427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023022 (2 * (n + 1)) : ℚ) / (Int.gcd (A023022 (2 * (n + 1))) (A026741 (n + 2)) : ℚ)

end

end A060473.P10826983519954552427

namespace A060473

/-- `A023022(2*(n+1))/gcd(A023022(2*(n+1)), A026741(n+2))` -/
def P10826983519954552427.Spec : Prop :=
  ∀ n, P10826983519954552427.a n = (A060473 (n + 1) : ℚ)

end A060473

/-! ## A060473.P8213756360314200669

`A164306(A000010(n+1)+∑[n+1])`
-/

namespace A060473.P8213756360314200669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164306 (A000010 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A060473.P8213756360314200669

namespace A060473

/-- `A164306(A000010(n+1)+∑[n+1])` -/
def P8213756360314200669.Spec : Prop :=
  ∀ n, P8213756360314200669.a n = A060473 (n + 1)

end A060473

/-!
# A060474: a(n) = denominator of phi(n)/(n+1), where phi(n) is Euler's phi, A000010.

The programs for A060474, the canonical program `A060474.P10685425146363834935` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060474 has offset 1).

The definition of A060474 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060474.P10685425146363834935

`(2+n)/A058656(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060474

/-- `(2+n)/A058656(n+1)` -/
def P10685425146363834935.Spec : Prop :=
  ∀ n, P10685425146363834935.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P14314583381190325684

`(n+2)/gcd(n+2, A000010(n+1))`
-/

namespace A060474.P14314583381190325684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Int.gcd (n + 2 : ℤ) (A000010 (n + 1)) : ℚ)

end

end A060474.P14314583381190325684

namespace A060474

/-- `(n+2)/gcd(n+2, A000010(n+1))` -/
def P14314583381190325684.Spec : Prop :=
  ∀ n, P14314583381190325684.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P5071470805407814855

`(n+2)/gcd(A023900(n+1), A062830(n+1))`
-/

namespace A060474.P5071470805407814855
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Int.gcd (A023900 (n + 1)) (A062830 (n + 1)) : ℚ)

end

end A060474.P5071470805407814855

namespace A060474

/-- `(n+2)/gcd(A023900(n+1), A062830(n+1))` -/
def P5071470805407814855.Spec : Prop :=
  ∀ n, P5071470805407814855.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P9795009009005522952

`lcm(n+2, A173557(n+1))/A173557(n+1)`
-/

namespace A060474.P9795009009005522952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 2 : ℤ) (A173557 (n + 1)) : ℚ) / (A173557 (n + 1) : ℚ)

end

end A060474.P9795009009005522952

namespace A060474

/-- `lcm(n+2, A173557(n+1))/A173557(n+1)` -/
def P9795009009005522952.Spec : Prop :=
  ∀ n, P9795009009005522952.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P4312748376750588181

`A020725(n+1)/gcd(A002618(n+1), A020725(n+1))`
-/

namespace A060474.P4312748376750588181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020725 (n + 1) : ℚ) / (Int.gcd (A002618 (n + 1)) (A020725 (n + 1)) : ℚ)

end

end A060474.P4312748376750588181

namespace A060474

/-- `A020725(n+1)/gcd(A002618(n+1), A020725(n+1))` -/
def P4312748376750588181.Spec : Prop :=
  ∀ n, P4312748376750588181.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P3226283426282908042

`A168059(n+1)/gcd(A168059(n+1), A299822(n+1))`
-/

namespace A060474.P3226283426282908042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168059 (n + 1) : ℚ) / (Int.gcd (A168059 (n + 1)) (A299822 (n + 1)) : ℚ)

end

end A060474.P3226283426282908042

namespace A060474

/-- `A168059(n+1)/gcd(A168059(n+1), A299822(n+1))` -/
def P3226283426282908042.Spec : Prop :=
  ∀ n, P3226283426282908042.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P3788150235756790619

`lcm(A000010(2*(n+1)), A131738(n+1))/A000010(2*(n+1))`
-/

namespace A060474.P3788150235756790619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000010 (2 * (n + 1))) (A131738 (n + 1)) : ℚ) / (A000010 (2 * (n + 1)) : ℚ)

end

end A060474.P3788150235756790619

namespace A060474

/-- `lcm(A000010(2*(n+1)), A131738(n+1))/A000010(2*(n+1))` -/
def P3788150235756790619.Spec : Prop :=
  ∀ n, P3788150235756790619.a n = (A060474 (n + 1) : ℚ)

end A060474

/-! ## A060474.P6982640168427263215

`A054531((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1+∑[n]+n)`
-/

namespace A060474.P6982640168427263215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1 + ((∑ j ∈ Finset.range (n + 1), f3 j + n : ℕ) : ℚ))).toNat

end

end A060474.P6982640168427263215

namespace A060474

/-- `A054531((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1+∑[n]+n)` -/
def P6982640168427263215.Spec : Prop :=
  ∀ n, P6982640168427263215.a n = A060474 (n + 1)

end A060474

/-!
# A060475: Triangular array formed from successive differences of factorial numbers, then with factorials removed.

The programs for A060475, the canonical program `A060475.P17202225269885659723` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060475 has offset 0).

The definition of A060475 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A047920, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060475.P12924120429250542906

`A076732(C(row(n)+1, 2)+col(n)+1)/(col(n)+1)`
-/

namespace A060475.P12924120429250542906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076732 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A060475.P12924120429250542906

namespace A060475

/-- `A076732(C(row(n)+1, 2)+col(n)+1)/(col(n)+1)` -/
def P12924120429250542906.Spec : Prop :=
  ∀ n, P12924120429250542906.a n = (A060475 n : ℚ)

end A060475

/-! ## A060475.P17202225269885659723

`A047920(C(row(n)+1, 2)+col(n))/(row(n)-col(n))!`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060475

/-- `A047920(C(row(n)+1, 2)+col(n))/(row(n)-col(n))!` -/
def P17202225269885659723.Spec : Prop :=
  ∀ n, P17202225269885659723.a n = (A060475 n : ℚ)

end A060475

/-! ## A060475.P9234065763977217028

`A247490(comp[∑[n]])`
-/

namespace A060475.P9234065763977217028
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247490 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A060475.P9234065763977217028

namespace A060475

/-- `A247490(comp[∑[n]])` -/
def P9234065763977217028.Spec : Prop :=
  ∀ n, P9234065763977217028.a n = A060475 n

end A060475

/-! ## A060475.P7092244882807283114

`A086764(A061579(n))`
-/

namespace A060475.P7092244882807283114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086764 (A061579 n).toNat

end

end A060475.P7092244882807283114

namespace A060475

/-- `A086764(A061579(n))` -/
def P7092244882807283114.Spec : Prop :=
  ∀ n, P7092244882807283114.a n = A060475 n

end A060475

/-! ## A060475.P7450842486141676404

`A008279(n)-A324362(n)`
-/

namespace A060475.P7450842486141676404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008279 n - A324362 n

end

end A060475.P7450842486141676404

namespace A060475

/-- `A008279(n)-A324362(n)` -/
def P7450842486141676404.Spec : Prop :=
  ∀ n, P7450842486141676404.a n = A060475 n

end A060475

/-! ## A060475.P10998632874489897742

`A076732(n+1)/A002260(n+1)`
-/

namespace A060475.P10998632874489897742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076732 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A060475.P10998632874489897742

namespace A060475

/-- `A076732(n+1)/A002260(n+1)` -/
def P10998632874489897742.Spec : Prop :=
  ∀ n, P10998632874489897742.a n = (A060475 n : ℚ)

end A060475

/-! ## A060475.P2102660677556736800

`A047920(n)/A119502(n)`
-/

namespace A060475.P2102660677556736800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047920 n : ℚ) / (A119502 n : ℚ)

end

end A060475.P2102660677556736800

namespace A060475

/-- `A047920(n)/A119502(n)` -/
def P2102660677556736800.Spec : Prop :=
  ∀ n, P2102660677556736800.a n = (A060475 n : ℚ)

end A060475

/-! ## A060475.P564045547033914059

`A047920(n)/gcd(A047920(n), A061312(n))`
-/

namespace A060475.P564045547033914059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047920 n : ℚ) / (Int.gcd (A047920 n) (A061312 n) : ℚ)

end

end A060475.P564045547033914059

namespace A060475

/-- `A047920(n)/gcd(A047920(n), A061312(n))` -/
def P564045547033914059.Spec : Prop :=
  ∀ n, P564045547033914059.a n = (A060475 n : ℚ)

end A060475

/-! ## A060475.P17088902153732962244

`A144089(n)/A007318(n)`
-/

namespace A060475.P17088902153732962244
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144089 n : ℚ) / (A007318 n : ℚ)

end

end A060475.P17088902153732962244

namespace A060475

/-- `A144089(n)/A007318(n)` -/
def P17088902153732962244.Spec : Prop :=
  ∀ n, P17088902153732962244.a n = (A060475 n : ℚ)

end A060475

/-!
# A060476: Let n = 2^e_2 * 3^e_3 * 5^e_5 * ... be the prime factorization of n; sequence gives n such that 1 + max{e_2, e_3, ...} is nonprime.

The programs for A060476, the canonical program `A060476.P7890283654538418770` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060476 has offset 1).

The definition of A060476 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060476.P7890283654538418770

`record[(1+n)*A005171(A051903(1+n)+1)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060476

/-- `record[(1+n)*A005171(A051903(1+n)+1)]` -/
def P7890283654538418770.Spec : Prop :=
  ∀ n, P7890283654538418770.a n = A060476 (n + 1)

theorem P7890283654538418770.correct : P7890283654538418770.Spec := by
  intro n
  simp only [A060476, Nat.add_sub_cancel]

end A060476

/-! ## A060476.P594878815054281814

`eq[1, A005171(A051903(n+1)+1)]+1`
-/

namespace A060476.P594878815054281814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A051903 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060476.P594878815054281814

namespace A060476

/-- `eq[1, A005171(A051903(n+1)+1)]+1` -/
def P594878815054281814.Spec : Prop :=
  ∀ n, (P594878815054281814.a n : ℤ) = A060476 (n + 1)

end A060476

/-! ## A060476.P14051989955608977365

`lt[0, A349386(A051903(n+1)+1)]+1`
-/

namespace A060476.P14051989955608977365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349386 (A051903 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A060476.P14051989955608977365

namespace A060476

/-- `lt[0, A349386(A051903(n+1)+1)]+1` -/
def P14051989955608977365.Spec : Prop :=
  ∀ n, (P14051989955608977365.a n : ℤ) = A060476 (n + 1)

end A060476

/-! ## A060476.P17998167235394578696

`comp[A096432(n+1)-1]+1`
-/

namespace A060476.P17998167235394578696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096432 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060476.P17998167235394578696

namespace A060476

/-- `comp[A096432(n+1)-1]+1` -/
def P17998167235394578696.Spec : Prop :=
  ∀ n, (P17998167235394578696.a n : ℤ) = A060476 (n + 1)

end A060476

/-! ## A060476.P4118300911051399223

`eq[1, A005171(A067132(n+1))]+1`
-/

namespace A060476.P4118300911051399223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A067132 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060476.P4118300911051399223

namespace A060476

/-- `eq[1, A005171(A067132(n+1))]+1` -/
def P4118300911051399223.Spec : Prop :=
  ∀ n, (P4118300911051399223.a n : ℤ) = A060476 (n + 1)

end A060476

/-! ## A060476.P4242463480175823874

`record[A000027(n+1)*A005171(A067132(n+1))]`
-/

namespace A060476.P4242463480175823874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A005171 (A067132 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060476.P4242463480175823874

namespace A060476

/-- `record[A000027(n+1)*A005171(A067132(n+1))]` -/
def P4242463480175823874.Spec : Prop :=
  ∀ n, P4242463480175823874.a n = A060476 (n + 1)

end A060476

/-! ## A060476.P11233557681910664935

`record[A005171(A067132(n+1))*A008619(2*n)]`
-/

namespace A060476.P11233557681910664935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A067132 (n + 1)).toNat * A008619 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060476.P11233557681910664935

namespace A060476

/-- `record[A005171(A067132(n+1))*A008619(2*n)]` -/
def P11233557681910664935.Spec : Prop :=
  ∀ n, P11233557681910664935.a n = A060476 (n + 1)

end A060476

/-!
# A060477: Number of orbits of length n in map whose periodic points are A000051.

The programs for A060477, the canonical program `A060477.P6876698066905796161` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060477 has offset 1).

The definition of A060477 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060477.P6876698066905796161

`1/(n+1)*∑{d}[n+1, A008683(#)*A000051((n+1)/#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060477

/-- `1/(n+1)*∑{d}[n+1, A008683(#)*A000051((n+1)/#)]` -/
def P6876698066905796161.Spec : Prop :=
  ∀ n, P6876698066905796161.a n = (A060477 (n + 1) : ℚ)

end A060477

/-! ## A060477.P1052643733623025021

`or(char[n^9], A001037(n+1))`
-/

namespace A060477.P1052643733623025021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 9

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A001037 (n + 1))

end

end A060477.P1052643733623025021

namespace A060477

/-- `or(char[n^9], A001037(n+1))` -/
def P1052643733623025021.Spec : Prop :=
  ∀ n, P1052643733623025021.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P16625945214613867475

`xor(xor(A059966(n+1), T(n-2,k-1)), T(n-2,k-1))` with `a(0)=3`
-/

namespace A060477.P16625945214613867475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  Int.xor (Int.xor (A059966 (n + 1)) (SequenceMachineLib.triUp2Left a n)) (SequenceMachineLib.triUp2Left a n)

end

end A060477.P16625945214613867475

namespace A060477

/-- `xor(xor(A059966(n+1), T(n-2,k-1)), T(n-2,k-1))` -/
def P16625945214613867475.Spec : Prop :=
  ∀ n, P16625945214613867475.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P3043169440346610211

`A001037(n+1)+A000007(n)`
-/

namespace A060477.P3043169440346610211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) + A000007 n

end

end A060477.P3043169440346610211

namespace A060477

/-- `A001037(n+1)+A000007(n)` -/
def P3043169440346610211.Spec : Prop :=
  ∀ n, P3043169440346610211.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P8521254544526657578

`A059966(n+1)+A000038(n)`
-/

namespace A060477.P8521254544526657578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059966 (n + 1) + A000038 n

end

end A060477.P8521254544526657578

namespace A060477

/-- `A059966(n+1)+A000038(n)` -/
def P8521254544526657578.Spec : Prop :=
  ∀ n, P8521254544526657578.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P15833589875786791386

`lcm(A059966(n+1), A109007(n))`
-/

namespace A060477.P15833589875786791386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A059966 (n + 1)) (A109007 n)

end

end A060477.P15833589875786791386

namespace A060477

/-- `lcm(A059966(n+1), A109007(n))` -/
def P15833589875786791386.Spec : Prop :=
  ∀ n, (P15833589875786791386.a n : ℤ) = A060477 (n + 1)

end A060477

/-! ## A060477.P3868574444222237225

`A001037(n+1)+1-A057427(n)`
-/

namespace A060477.P3868574444222237225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) + 1 - A057427 n

end

end A060477.P3868574444222237225

namespace A060477

/-- `A001037(n+1)+1-A057427(n)` -/
def P3868574444222237225.Spec : Prop :=
  ∀ n, P3868574444222237225.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P809128893563941523

`A001037(n+1)-A154955(n+2)`
-/

namespace A060477.P809128893563941523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) - A154955 (n + 2)

end

end A060477.P809128893563941523

namespace A060477

/-- `A001037(n+1)-A154955(n+2)` -/
def P809128893563941523.Spec : Prop :=
  ∀ n, P809128893563941523.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P9484815603918136157

`A036987(2*n)+A001037(n+1)`
-/

namespace A060477.P9484815603918136157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n) + A001037 (n + 1)

end

end A060477.P9484815603918136157

namespace A060477

/-- `A036987(2*n)+A001037(n+1)` -/
def P9484815603918136157.Spec : Prop :=
  ∀ n, P9484815603918136157.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P7977078221791387838

`A001037(n+1)+and(1, A004016(n))`
-/

namespace A060477.P7977078221791387838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) + Int.land 1 (A004016 n)

end

end A060477.P7977078221791387838

namespace A060477

/-- `A001037(n+1)+and(1, A004016(n))` -/
def P7977078221791387838.Spec : Prop :=
  ∀ n, P7977078221791387838.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P2953060076085024638

`or(A001037(n+1), A059966(n+1))`
-/

namespace A060477.P2953060076085024638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001037 (n + 1)) (A059966 (n + 1))

end

end A060477.P2953060076085024638

namespace A060477

/-- `or(A001037(n+1), A059966(n+1))` -/
def P2953060076085024638.Spec : Prop :=
  ∀ n, P2953060076085024638.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P16273336748933064519

`xor(A000007(n), A001037(-xor(n, -1)))`
-/

namespace A060477.P16273336748933064519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 n) (A001037 (-Int.xor (n : ℤ) (-1)).toNat)

end

end A060477.P16273336748933064519

namespace A060477

/-- `xor(A000007(n), A001037(-xor(n, -1)))` -/
def P16273336748933064519.Spec : Prop :=
  ∀ n, P16273336748933064519.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P14963608131619892559

`A059966(n+1)+A153881(n+1)+1`
-/

namespace A060477.P14963608131619892559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059966 (n + 1) + (A153881 (n + 1) + 1)

end

end A060477.P14963608131619892559

namespace A060477

/-- `A059966(n+1)+A153881(n+1)+1` -/
def P14963608131619892559.Spec : Prop :=
  ∀ n, P14963608131619892559.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P12765443890479598569

`A001037(n+1)+2-A036453(n+1)`
-/

namespace A060477.P12765443890479598569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) + (2 - A036453 (n + 1))

end

end A060477.P12765443890479598569

namespace A060477

/-- `A001037(n+1)+2-A036453(n+1)` -/
def P12765443890479598569.Spec : Prop :=
  ∀ n, P12765443890479598569.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P15358644390767260426

`A010051(2*(n+1))+A001037(n+1)`
-/

namespace A060477.P15358644390767260426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1)) + A001037 (n + 1)

end

end A060477.P15358644390767260426

namespace A060477

/-- `A010051(2*(n+1))+A001037(n+1)` -/
def P15358644390767260426.Spec : Prop :=
  ∀ n, P15358644390767260426.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P9017580375315650784

`A049084(2*(n+1))+A001037(n+1)`
-/

namespace A060477.P9017580375315650784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (2 * (n + 1)) + A001037 (n + 1)

end

end A060477.P9017580375315650784

namespace A060477

/-- `A049084(2*(n+1))+A001037(n+1)` -/
def P9017580375315650784.Spec : Prop :=
  ∀ n, P9017580375315650784.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P16909420328158896886

`A154955(2*n+1)+A001037(n+1)`
-/

namespace A060477.P16909420328158896886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (2 * n + 1) + A001037 (n + 1)

end

end A060477.P16909420328158896886

namespace A060477

/-- `A154955(2*n+1)+A001037(n+1)` -/
def P16909420328158896886.Spec : Prop :=
  ∀ n, P16909420328158896886.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P16332702301276002548

`A004277(n)+A001037(n+1)-2*n`
-/

namespace A060477.P16332702301276002548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n + A001037 (n + 1) - (2 * n : ℤ)

end

end A060477.P16332702301276002548

namespace A060477

/-- `A004277(n)+A001037(n+1)-2*n` -/
def P16332702301276002548.Spec : Prop :=
  ∀ n, P16332702301276002548.a n = A060477 (n + 1)

end A060477

/-! ## A060477.P10875903979451441096

`A001037(n+1)+A097946(2*n+1)/2`
-/

namespace A060477.P10875903979451441096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001037 (n + 1) : ℚ) + (A097946 (2 * n + 1) : ℚ) / 2

end

end A060477.P10875903979451441096

namespace A060477

/-- `A001037(n+1)+A097946(2*n+1)/2` -/
def P10875903979451441096.Spec : Prop :=
  ∀ n, P10875903979451441096.a n = (A060477 (n + 1) : ℚ)

end A060477

/-! ## A060477.P9772562190415391873

`A001037(n+1)+val(A102659(n+1)+1, 2)`
-/

namespace A060477.P9772562190415391873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) + (SequenceMachineLib.valuation (A102659 (n + 1) + 1).toNat 2 : ℤ)

end

end A060477.P9772562190415391873

namespace A060477

/-- `A001037(n+1)+val(A102659(n+1)+1, 2)` -/
def P9772562190415391873.Spec : Prop :=
  ∀ n, P9772562190415391873.a n = A060477 (n + 1)

end A060477

/-!
# A060480: Number of orbits of length n in map whose periodic points come from A059990.

The programs for A060480, there is no canonical definition to state claims against.
-/

/-! ## A060480.P14751154149321893367

`and(A107824(A107849(n+2)), A107847(n+1))`
-/

namespace A060480.P14751154149321893367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107824 (A107849 (n + 2)).toNat) (A107847 (n + 1))

end

end A060480.P14751154149321893367

/-!
# A060482: New record highs reached in A060030.

The programs for A060482, the canonical program `A060482.P16684208834301054037` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060482 has offset 1).

The definition of A060482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060482.P17573240587329085936

`ogf((1+x-x^2+2x^4)/(1-x-2x^2+2x^3))`
-/

namespace A060482.P17573240587329085936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 0, 2] [1, -1, -2, 2] n

end

end A060482.P17573240587329085936

namespace A060482

/-- `ogf((1+x-x^2+2x^4)/(1-x-2x^2+2x^3))` -/
def P17573240587329085936.Spec : Prop :=
  ∀ n, P17573240587329085936.a n = A060482 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17573240587329085936.correct : P17573240587329085936.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060482, Nat.add_sub_cancel, A060482.P17573240587329085936.a, A060482.P16684208834301054037.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060482

/-! ## A060482.P16684208834301054037

`2*a(n-2)+3` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060482

/-- `2*a(n-2)+3` -/
def P16684208834301054037.Spec : Prop :=
  ∀ n, (P16684208834301054037.a n : ℤ) = A060482 (n + 1)

theorem P16684208834301054037.correct : P16684208834301054037.Spec := by
  intro n
  simp only [A060482, Nat.add_sub_cancel]

end A060482

/-! ## A060482.P13713592624307927634

`a(n-1)+2^floor(n/2)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5`
-/

namespace A060482.P13713592624307927634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 3, 5] fun n a =>
  a (n - 1) + (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A060482.P13713592624307927634

namespace A060482

/-- `a(n-1)+2^floor(n/2)` -/
def P13713592624307927634.Spec : Prop :=
  ∀ n, P13713592624307927634.a n = (A060482 (n + 1) : ℚ)

end A060482

/-! ## A060482.P14043611076967801938

`∑[2^floor(n/2)-char[2]]`
-/

namespace A060482.P14043611076967801938
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060482.P14043611076967801938

namespace A060482

/-- `∑[2^floor(n/2)-char[2]]` -/
def P14043611076967801938.Spec : Prop :=
  ∀ n, P14043611076967801938.a n = (A060482 (n + 1) : ℚ)

end A060482

/-! ## A060482.P4199316039572641174

`lcm(2, a(n-2))+3` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A060482.P4199316039572641174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  Nat.lcm 2 (a (n - 2)) + 3

end

end A060482.P4199316039572641174

namespace A060482

/-- `lcm(2, a(n-2))+3` -/
def P4199316039572641174.Spec : Prop :=
  ∀ n, (P4199316039572641174.a n : ℤ) = A060482 (n + 1)

end A060482

/-! ## A060482.P923562651832300106

`record[2*T(n-1,k)+3]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=1`
-/

namespace A060482.P923562651832300106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 1, 1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060482.P923562651832300106

namespace A060482

/-- `record[2*T(n-1,k)+3]` -/
def P923562651832300106.Spec : Prop :=
  ∀ n, (P923562651832300106.a n : ℤ) = A060482 (n + 1)

end A060482

/-! ## A060482.P17382001951711813081

`∑[2*a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4`
-/

namespace A060482.P17382001951711813081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 4] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060482.P17382001951711813081

namespace A060482

/-- `∑[2*a(n-2)]` -/
def P17382001951711813081.Spec : Prop :=
  ∀ n, (P17382001951711813081.a n : ℤ) = A060482 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17382001951711813081.correct : P17382001951711813081.Spec := by
  sequence_tactic Tactics.keepers_merged [A060482] [A060482.P17382001951711813081.f1, A060482.P17382001951711813081.a, A060482.P16684208834301054037.a] []

end A060482

/-! ## A060482.P3599485194500933265

`a(n-2)+a(n-2)+3` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5`
-/

namespace A060482.P3599485194500933265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 5] fun n a =>
  a (n - 2) + a (n - 2) + 3

end

end A060482.P3599485194500933265

namespace A060482

/-- `a(n-2)+a(n-2)+3` -/
def P3599485194500933265.Spec : Prop :=
  ∀ n, (P3599485194500933265.a n : ℤ) = A060482 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3599485194500933265.correct : P3599485194500933265.Spec := by
  intro n
  simp only [A060482, Nat.add_sub_cancel, A060482.P3599485194500933265.a, A060482.P16684208834301054037.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A060482

/-! ## A060482.P16241498822793254137

`A158780(n+2)+a(n-1)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A060482.P16241498822793254137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  A158780 (n + 2) + a (n - 1)

end

end A060482.P16241498822793254137

namespace A060482

/-- `A158780(n+2)+a(n-1)` -/
def P16241498822793254137.Spec : Prop :=
  ∀ n, P16241498822793254137.a n = A060482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16241498822793254137.correct : P16241498822793254137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060482] [A060482.P16241498822793254137.a, A060482.P16684208834301054037.a] [A158780, A158780.P14805444417345533651.a]

end A060482

/-! ## A060482.P16639757798118014302

`A027383(n)-A157928(n)`
-/

namespace A060482.P16639757798118014302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n - A157928 n

end

end A060482.P16639757798118014302

namespace A060482

/-- `A027383(n)-A157928(n)` -/
def P16639757798118014302.Spec : Prop :=
  ∀ n, P16639757798118014302.a n = A060482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16639757798118014302.correct : P16639757798118014302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060482] [A060482.P16639757798118014302.a, A060482.P16684208834301054037.a] [A027383, A027383.P10469167402787846246.a, A157928, A157928.P16800723605722859619.a]

end A060482

/-! ## A060482.P7881081174651300845

`xor(A169585(n), A354788(n))`
-/

namespace A060482.P7881081174651300845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A169585 n) (A354788 n)

end

end A060482.P7881081174651300845

namespace A060482

/-- `xor(A169585(n), A354788(n))` -/
def P7881081174651300845.Spec : Prop :=
  ∀ n, P7881081174651300845.a n = A060482 (n + 1)

end A060482

/-! ## A060482.P15892320587207851996

`A354788(n)+A019590(n+1)`
-/

namespace A060482.P15892320587207851996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354788 n + A019590 (n + 1)

end

end A060482.P15892320587207851996

namespace A060482

/-- `A354788(n)+A019590(n+1)` -/
def P15892320587207851996.Spec : Prop :=
  ∀ n, P15892320587207851996.a n = A060482 (n + 1)

end A060482

/-! ## A060482.P15226646897896007064

`∑[A016116(n)]-A328672(∑{e}[n, #])`
-/

namespace A060482.P15226646897896007064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A328672 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A060482.P15226646897896007064

namespace A060482

/-- `∑[A016116(n)]-A328672(∑{e}[n, #])` -/
def P15226646897896007064.Spec : Prop :=
  ∀ n, P15226646897896007064.a n = A060482 (n + 1)

end A060482

/-! ## A060482.P12373189789068662515

`2*A029744(n+1)-A158799(n)`
-/

namespace A060482.P12373189789068662515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029744 (n + 1) - A158799 n

end

end A060482.P12373189789068662515

namespace A060482

/-- `2*A029744(n+1)-A158799(n)` -/
def P12373189789068662515.Spec : Prop :=
  ∀ n, P12373189789068662515.a n = A060482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12373189789068662515.correct : P12373189789068662515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060482] [A060482.P12373189789068662515.a, A060482.P16684208834301054037.a] [A029744, A029744.P1115822501332250061.a, A158799, A158799.P6830527841790703141.a]

end A060482

/-! ## A060482.P15637556126833103630

`A027383(n)-A057427(n-A057427(n))`
-/

namespace A060482.P15637556126833103630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n - A057427 ((n : ℤ) - A057427 n).toNat

end

end A060482.P15637556126833103630

namespace A060482

/-- `A027383(n)-A057427(n-A057427(n))` -/
def P15637556126833103630.Spec : Prop :=
  ∀ n, P15637556126833103630.a n = A060482 (n + 1)

end A060482

/-! ## A060482.P3553908316771458110

`A354788(n)+A187036(n+1)*A187036(n)`
-/

namespace A060482.P3553908316771458110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354788 n + A187036 (n + 1) * A187036 n

end

end A060482.P3553908316771458110

namespace A060482

/-- `A354788(n)+A187036(n+1)*A187036(n)` -/
def P3553908316771458110.Spec : Prop :=
  ∀ n, P3553908316771458110.a n = A060482 (n + 1)

end A060482

/-! ## A060482.P6047875237433002710

`A156665(A000124(n)-n)+n`
-/

namespace A060482.P6047875237433002710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156665 (A000124 n - (n : ℤ)).toNat + (n : ℤ)

end

end A060482.P6047875237433002710

namespace A060482

/-- `A156665(A000124(n)-n)+n` -/
def P6047875237433002710.Spec : Prop :=
  ∀ n, P6047875237433002710.a n = A060482 (n + 1)

end A060482

/-! ## A060482.P9629966660735235567

`A027383(n)-A057427(n²-n)`
-/

namespace A060482.P9629966660735235567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n - A057427 (n ^ 2 - n)

end

end A060482.P9629966660735235567

namespace A060482

/-- `A027383(n)-A057427(n²-n)` -/
def P9629966660735235567.Spec : Prop :=
  ∀ n, P9629966660735235567.a n = A060482 (n + 1)

end A060482

/-!
# A060483: Number of 5-block tricoverings of an n-set.

The programs for A060483, the canonical program `A060483.P1356912622763362339` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060483 has offset 3).

The definition of A060483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060483.P1356912622763362339

`ogf((3+6x)/(1-17x+84x^2-148x^3+80x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060483

/-- `ogf((3+6x)/(1-17x+84x^2-148x^3+80x^4))` -/
def P1356912622763362339.Spec : Prop :=
  ∀ n, P1356912622763362339.a n = A060483 (n + 3)

theorem P1356912622763362339.correct : P1356912622763362339.Spec := by
  intro n
  simp only [A060483, Nat.add_sub_cancel]

end A060483

/-! ## A060483.P838085303690632603

`(45*2^(n+3)-15*4^(n+3)+10^(n+3)-40)/120`
-/

namespace A060483.P838085303690632603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((45 * 2 ^ (n + 3) : ℤ) - (15 * 4 ^ (n + 3) : ℤ) + (10 ^ (n + 3) : ℤ) - 40 : ℚ) / 120

end

end A060483.P838085303690632603

namespace A060483

/-- `(45*2^(n+3)-15*4^(n+3)+10^(n+3)-40)/120` -/
def P838085303690632603.Spec : Prop :=
  ∀ n, P838085303690632603.a n = (A060483 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P838085303690632603.correct : P838085303690632603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060483, Nat.add_sub_cancel, A060483.P838085303690632603.a, A060483.P1356912622763362339.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060483

/-! ## A060483.P10332050572339520358

`∑[3*2^n*∑[A083421(n)]]`
-/

namespace A060483.P10332050572339520358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083421 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * 2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060483.P10332050572339520358

namespace A060483

/-- `∑[3*2^n*∑[A083421(n)]]` -/
def P10332050572339520358.Spec : Prop :=
  ∀ n, P10332050572339520358.a n = A060483 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10332050572339520358.correct : P10332050572339520358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060483] [A060483.P10332050572339520358.f2, A060483.P10332050572339520358.f1, A060483.P10332050572339520358.a, A060483.P1356912622763362339.a] [A083421, A083421.P1399992890581231993.a]

end A060483

/-! ## A060483.P10807884915638087744

`A060487((n+1)²+3)`
-/

namespace A060483.P10807884915638087744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060487 ((n + 1) ^ 2 + 3)

end

end A060483.P10807884915638087744

namespace A060483

/-- `A060487((n+1)²+3)` -/
def P10807884915638087744.Spec : Prop :=
  ∀ n, P10807884915638087744.a n = A060483 (n + 3)

end A060483

/-! ## A060483.P9157157276194808926

`record[A060487(A000463(n+1)+3)]`
-/

namespace A060483.P9157157276194808926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060487 (A000463 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060483.P9157157276194808926

namespace A060483

/-- `record[A060487(A000463(n+1)+3)]` -/
def P9157157276194808926.Spec : Prop :=
  ∀ n, P9157157276194808926.a n = A060483 (n + 3)

end A060483

/-!
# A060484: Number of 6-block tricoverings of an n-set.

The programs for A060484, there is no canonical definition to state claims against.
-/

/-! ## A060484.P1263200052478072315

`A060487((n+1)²+4)`
-/

namespace A060484.P1263200052478072315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060487 ((n + 1) ^ 2 + 4)

end

end A060484.P1263200052478072315

/-!
# A060485: Number of 7-block tricoverings of an n-set.

The programs for A060485, there is no canonical definition to state claims against.
-/

/-! ## A060485.P8733943207617725696

`A060487((n+2)²+5)`
-/

namespace A060485.P8733943207617725696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060487 ((n + 2) ^ 2 + 5)

end

end A060485.P8733943207617725696

/-!
# A060486: Tricoverings of an n-set.

The programs for A060486, there is no canonical definition to state claims against.
-/

/-! ## A060486.P4438969818898987202

`A188445(∑[a(n-1)+1])` with `a(0)=5, a(1)=1, a(2)=3`
-/

namespace A060486.P4438969818898987202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 1, 3] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188445 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060486.P4438969818898987202

/-!
# A060488: Number of 4-block ordered tricoverings of an unlabeled n-set.

The programs for A060488, the canonical program `A060488.P15699752526811509753` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060488 has offset 3).

The definition of A060488 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060488.P16409814759803747704

`(n+12)*C(n+2, 2)/3`
-/

namespace A060488.P16409814759803747704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 12) * Nat.choose (n + 2) 2 : ℚ) / 3

end

end A060488.P16409814759803747704

namespace A060488

/-- `(n+12)*C(n+2, 2)/3` -/
def P16409814759803747704.Spec : Prop :=
  ∀ n, P16409814759803747704.a n = (A060488 (n + 3) : ℚ)

end A060488

/-! ## A060488.P9462500972363733838

`(n+1)*(n+2)*(n+12)/6`
-/

namespace A060488.P9462500972363733838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (n + 12) : ℚ) / 6

end

end A060488.P9462500972363733838

namespace A060488

/-- `(n+1)*(n+2)*(n+12)/6` -/
def P9462500972363733838.Spec : Prop :=
  ∀ n, P9462500972363733838.a n = (A060488 (n + 3) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9462500972363733838.correct : P9462500972363733838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A060488, Nat.add_sub_cancel, A060488.P9462500972363733838.a, A060488.P15699752526811509753.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A060488, Nat.add_sub_cancel, A060488.P9462500972363733838.a, A060488.P15699752526811509753.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060488

/-! ## A060488.P15699752526811509753

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=4, a(1)=13, a(2)=28, a(3)=50`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060488

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P15699752526811509753.Spec : Prop :=
  ∀ n, P15699752526811509753.a n = A060488 (n + 3)

theorem P15699752526811509753.correct : P15699752526811509753.Spec := by
  intro n
  simp only [A060488, Nat.add_sub_cancel]

end A060488

/-! ## A060488.P9831328643210823238

`∑[∑[4+gcd(n, n)]]`
-/

namespace A060488.P9831328643210823238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + Nat.gcd n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P9831328643210823238

namespace A060488

/-- `∑[∑[4+gcd(n, n)]]` -/
def P9831328643210823238.Spec : Prop :=
  ∀ n, (P9831328643210823238.a n : ℤ) = A060488 (n + 3)

end A060488

/-! ## A060488.P4432554268949894130

`∑[∑[4+and(n, n)]]`
-/

namespace A060488.P4432554268949894130
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + Nat.land n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P4432554268949894130

namespace A060488

/-- `∑[∑[4+and(n, n)]]` -/
def P4432554268949894130.Spec : Prop :=
  ∀ n, (P4432554268949894130.a n : ℤ) = A060488 (n + 3)

end A060488

/-! ## A060488.P1653881277571437837

`∑[∑[4+or(n, n)]]`
-/

namespace A060488.P1653881277571437837
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + Nat.lor n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P1653881277571437837

namespace A060488

/-- `∑[∑[4+or(n, n)]]` -/
def P1653881277571437837.Spec : Prop :=
  ∀ n, (P1653881277571437837.a n : ℤ) = A060488 (n + 3)

end A060488

/-! ## A060488.P5115382815640124490

`∑[∑[3-xor(n, -1)]]`
-/

namespace A060488.P5115382815640124490
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.xor (n : ℤ) (-1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P5115382815640124490

namespace A060488

/-- `∑[∑[3-xor(n, -1)]]` -/
def P5115382815640124490.Spec : Prop :=
  ∀ n, P5115382815640124490.a n = A060488 (n + 3)

end A060488

/-! ## A060488.P14468878795448941865

`∑[∑[acos(cos(2))²+n]]`
-/

namespace A060488.P14468878795448941865
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos (2 : ℝ)) ^ 2 + (n : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P14468878795448941865

namespace A060488

/-- `∑[∑[acos(cos(2))²+n]]` -/
def P14468878795448941865.Spec : Prop :=
  ∀ n, P14468878795448941865.a n = (A060488 (n + 3) : ℝ)

end A060488

/-! ## A060488.P12953832764057564479

`∑[(n+2)²-C(n, 2)]`
-/

namespace A060488.P12953832764057564479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P12953832764057564479

namespace A060488

/-- `∑[(n+2)²-C(n, 2)]` -/
def P12953832764057564479.Spec : Prop :=
  ∀ n, P12953832764057564479.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P12953832764057564479.correct : P12953832764057564479.Spec := by
  sequence_tactic Tactics.keepers_merged [A060488] [A060488.P12953832764057564479.f1, A060488.P12953832764057564479.a, A060488.P15699752526811509753.a] []

end A060488

/-! ## A060488.P5615964618751899903

`∑[∑[ogf((4-3x)/(1-2x+x^2))]]`
-/

namespace A060488.P5615964618751899903
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P5615964618751899903

namespace A060488

/-- `∑[∑[ogf((4-3x)/(1-2x+x^2))]]` -/
def P5615964618751899903.Spec : Prop :=
  ∀ n, P5615964618751899903.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P5615964618751899903.correct : P5615964618751899903.Spec := by
  sequence_tactic Tactics.keepers_merged [A060488] [A060488.P5615964618751899903.f2, A060488.P5615964618751899903.f1, A060488.P5615964618751899903.a, A060488.P15699752526811509753.a] []

end A060488

/-! ## A060488.P2852842249377830682

`ogf((4-3x)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A060488.P2852842249377830682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -3] [1, -4, 6, -4, 1] n

end

end A060488.P2852842249377830682

namespace A060488

/-- `ogf((4-3x)/(1-4x+6x^2-4x^3+x^4))` -/
def P2852842249377830682.Spec : Prop :=
  ∀ n, P2852842249377830682.a n = A060488 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P2852842249377830682.correct : P2852842249377830682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060488, Nat.add_sub_cancel, A060488.P2852842249377830682.a, A060488.P15699752526811509753.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060488

/-! ## A060488.P2894244447557023544

`C(n+4, 3)+n*(n+2)`
-/

namespace A060488.P2894244447557023544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 4) 3 + n * (n + 2)

end

end A060488.P2894244447557023544

namespace A060488

/-- `C(n+4, 3)+n*(n+2)` -/
def P2894244447557023544.Spec : Prop :=
  ∀ n, (P2894244447557023544.a n : ℤ) = A060488 (n + 3)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2894244447557023544.correct : P2894244447557023544.Spec := by
  sequence_tactic Tactics.offset_window_closers [A060488] [A060488.P2894244447557023544.a, A060488.P15699752526811509753.a] []

end A060488

/-! ## A060488.P8181935780971154846

`∑[∑[2*a(n-2)-n]]` with `a(0)=4, a(1)=5`
-/

namespace A060488.P8181935780971154846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 5] fun n f2 =>
  2 * f2 (n - 2) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P8181935780971154846

namespace A060488

/-- `∑[∑[2*a(n-2)-n]]` -/
def P8181935780971154846.Spec : Prop :=
  ∀ n, P8181935780971154846.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P8181935780971154846.correct : P8181935780971154846.Spec := by
  sequence_tactic Tactics.keepers_merged [A060488] [A060488.P8181935780971154846.f2, A060488.P8181935780971154846.f1, A060488.P8181935780971154846.a, A060488.P15699752526811509753.a] []

end A060488

/-! ## A060488.P6261068567114745371

`∑[∑[n]]-∑[a(n-1)-4]` with `a(0)=-4`
-/

namespace A060488.P6261068567114745371
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-4] fun n f3 =>
  f3 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f3 j

end

end A060488.P6261068567114745371

namespace A060488

/-- `∑[∑[n]]-∑[a(n-1)-4]` -/
def P6261068567114745371.Spec : Prop :=
  ∀ n, P6261068567114745371.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P6261068567114745371.correct : P6261068567114745371.Spec := by
  sequence_tactic Tactics.keepers_merged [A060488] [A060488.P6261068567114745371.f2, A060488.P6261068567114745371.f1, A060488.P6261068567114745371.f3, A060488.P6261068567114745371.a, A060488.P15699752526811509753.a] []

end A060488

/-! ## A060488.P14425125483153505686

`∑[∑[A020705(n)]]`
-/

namespace A060488.P14425125483153505686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060488.P14425125483153505686

namespace A060488

/-- `∑[∑[A020705(n)]]` -/
def P14425125483153505686.Spec : Prop :=
  ∀ n, P14425125483153505686.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14425125483153505686.correct : P14425125483153505686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060488] [A060488.P14425125483153505686.f2, A060488.P14425125483153505686.f1, A060488.P14425125483153505686.a, A060488.P15699752526811509753.a] [A020705, A020705.P1213730512334166827.a]

end A060488

/-! ## A060488.P15319926546600652660

`A062748(n)+(n+1)²`
-/

namespace A060488.P15319926546600652660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062748 n + ((n + 1) ^ 2 : ℤ)

end

end A060488.P15319926546600652660

namespace A060488

/-- `A062748(n)+(n+1)²` -/
def P15319926546600652660.Spec : Prop :=
  ∀ n, P15319926546600652660.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15319926546600652660.correct : P15319926546600652660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060488] [A060488.P15319926546600652660.a, A060488.P15699752526811509753.a] [A062748, A062748.P14956383250975312494.a, A000292, A000292.P18322089543142633594.a]

end A060488

/-! ## A060488.P6783958835251477251

`A055831(n+4)-(n+1)`
-/

namespace A060488.P6783958835251477251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055831 (n + 4) - (n + 1 : ℤ)

end

end A060488.P6783958835251477251

namespace A060488

/-- `A055831(n+4)-(n+1)` -/
def P6783958835251477251.Spec : Prop :=
  ∀ n, P6783958835251477251.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6783958835251477251.correct : P6783958835251477251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060488] [A060488.P6783958835251477251.a, A060488.P15699752526811509753.a] [A055831, A055831.P14520623811707840446.a]

end A060488

/-! ## A060488.P15735705058528692940

`A264443(n)-2*(n-2)`
-/

namespace A060488.P15735705058528692940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n - 2 * ((n : ℤ) - 2)

end

end A060488.P15735705058528692940

namespace A060488

/-- `A264443(n)-2*(n-2)` -/
def P15735705058528692940.Spec : Prop :=
  ∀ n, P15735705058528692940.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15735705058528692940.correct : P15735705058528692940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060488] [A060488.P15735705058528692940.a, A060488.P15699752526811509753.a] [A264443, A264443.P17305780701701451161.a]

end A060488

/-! ## A060488.P13343098302641294007

`A023545(n+1)-2*(n+1)`
-/

namespace A060488.P13343098302641294007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) - (2 * (n + 1) : ℤ)

end

end A060488.P13343098302641294007

namespace A060488

/-- `A023545(n+1)-2*(n+1)` -/
def P13343098302641294007.Spec : Prop :=
  ∀ n, P13343098302641294007.a n = A060488 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13343098302641294007.correct : P13343098302641294007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060488] [A060488.P13343098302641294007.a, A060488.P15699752526811509753.a] [A023545, A023545.P13939464609245961382.a]

end A060488

/-!
# A060489: Number of 5-block ordered tricoverings of an unlabeled n-set.

The programs for A060489, there is no canonical definition to state claims against.
-/

/-! ## A060489.P5690442971615684333

`A079648(n)*A210449(A192717(n+1))`
-/

namespace A060489.P5690442971615684333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079648 n * A210449 (A192717 (n + 1)).toNat

end

end A060489.P5690442971615684333

/-!
# A060491: Number of ordered tricoverings of an unlabeled n-set.

The programs for A060491, there is no canonical definition to state claims against.
-/

/-! ## A060491.P9814529625509870025

`A331571(A167614(n+2))`
-/

namespace A060491.P9814529625509870025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331571 (A167614 (n + 2)).toNat

end

end A060491.P9814529625509870025

/-!
# A060493: A diagonal of A036969.

The programs for A060493, the canonical program `A060493.P11865629175478451463` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060493 has offset 0).

The definition of A060493 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060493.P11865629175478451463

`ogf((x+14x^2+21x^3+4x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060493

/-- `ogf((x+14x^2+21x^3+4x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P11865629175478451463.Spec : Prop :=
  ∀ n, P11865629175478451463.a n = A060493 n

theorem P11865629175478451463.correct : P11865629175478451463.Spec := by
  intro n
  simp only [A060493]

end A060493

/-! ## A060493.P353279907624219176

`n*(n+1)*(n+2)*(2*n+1)*(2*n+3)*(5*n-1)/360`
-/

namespace A060493.P353279907624219176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) * (n + 2) * (2 * n + 1) * (2 * n + 3) : ℤ) * ((5 * n : ℤ) - 1) : ℚ) / 360

end

end A060493.P353279907624219176

namespace A060493

/-- `n*(n+1)*(n+2)*(2*n+1)*(2*n+3)*(5*n-1)/360` -/
def P353279907624219176.Spec : Prop :=
  ∀ n, P353279907624219176.a n = (A060493 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P353279907624219176.correct : P353279907624219176.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060493, Nat.add_sub_cancel, A060493.P353279907624219176.a, A060493.P11865629175478451463.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060493

/-! ## A060493.P3007143546201719286

`n²*∑[n²]+a(n-1)` with `a(0)=0`
-/

namespace A060493.P3007143546201719286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j) + a (n - 1)

end

end A060493.P3007143546201719286

namespace A060493

/-- `n²*∑[n²]+a(n-1)` -/
def P3007143546201719286.Spec : Prop :=
  ∀ n, (P3007143546201719286.a n : ℤ) = A060493 n

/-- Found by the tactic `generating_function`. -/
theorem P3007143546201719286.correct : P3007143546201719286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060493, Nat.add_sub_cancel, A060493.P3007143546201719286.f1, A060493.P3007143546201719286.a, A060493.P11865629175478451463.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060493

/-! ## A060493.P10445692365086016200

`∑[C(n²+1, 2)]+C(∑[n²], 2)`
-/

namespace A060493.P10445692365086016200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2 + 1) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

end

end A060493.P10445692365086016200

namespace A060493

/-- `∑[C(n²+1, 2)]+C(∑[n²], 2)` -/
def P10445692365086016200.Spec : Prop :=
  ∀ n, (P10445692365086016200.a n : ℤ) = A060493 n

end A060493

/-! ## A060493.P8824501232747531274

`a(n-1)+∑[n²]/n^(-2)` with `a(0)=0`
-/

namespace A060493.P8824501232747531274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n : ℚ) ^ (-2 : ℤ)

end

end A060493.P8824501232747531274

namespace A060493

/-- `a(n-1)+∑[n²]/n^(-2)` -/
def P8824501232747531274.Spec : Prop :=
  ∀ n, P8824501232747531274.a n = (A060493 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8824501232747531274.correct : P8824501232747531274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060493, Nat.add_sub_cancel, A060493.P8824501232747531274.f1, A060493.P8824501232747531274.a, A060493.P11865629175478451463.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060493

/-! ## A060493.P4484900039871041030

`∑[Δ[n*∑[C(n, 2)]]/2*n*n]`
-/

namespace A060493.P4484900039871041030
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) / 2 * (n : ℚ) * (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060493.P4484900039871041030

namespace A060493

/-- `∑[Δ[n*∑[C(n, 2)]]/2*n*n]` -/
def P4484900039871041030.Spec : Prop :=
  ∀ n, P4484900039871041030.a n = (A060493 n : ℚ)

end A060493

/-! ## A060493.P14731282986499495689

`∑[A373561(n)]`
-/

namespace A060493.P14731282986499495689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373561 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060493.P14731282986499495689

namespace A060493

/-- `∑[A373561(n)]` -/
def P14731282986499495689.Spec : Prop :=
  ∀ n, P14731282986499495689.a n = A060493 n

end A060493

/-! ## A060493.P4809526327158529167

`∑[n²*A000330(n)]`
-/

namespace A060493.P4809526327158529167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A000330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060493.P4809526327158529167

namespace A060493

/-- `∑[n²*A000330(n)]` -/
def P4809526327158529167.Spec : Prop :=
  ∀ n, P4809526327158529167.a n = A060493 n

end A060493

/-! ## A060493.P15480360421399029438

`A079547(n+1)+C(∑[n²], 2)`
-/

namespace A060493.P15480360421399029438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079547 (n + 1) + (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)

end

end A060493.P15480360421399029438

namespace A060493

/-- `A079547(n+1)+C(∑[n²], 2)` -/
def P15480360421399029438.Spec : Prop :=
  ∀ n, P15480360421399029438.a n = A060493 n

end A060493

/-! ## A060493.P16392002662307242374

`∑[∑{#}[n, (#*n)²]]`
-/

namespace A060493.P16392002662307242374
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (k * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060493.P16392002662307242374

namespace A060493

/-- `∑[∑{#}[n, (#*n)²]]` -/
def P16392002662307242374.Spec : Prop :=
  ∀ n, (P16392002662307242374.a n : ℤ) = A060493 n

end A060493

/-! ## A060493.P4555906310723227665

`∑[n²*∑[fp[sqrt(n+1)]]]`
-/

namespace A060493.P4555906310723227665
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060493.P4555906310723227665

namespace A060493

/-- `∑[n²*∑[fp[sqrt(n+1)]]]` -/
def P4555906310723227665.Spec : Prop :=
  ∀ n, (P4555906310723227665.a n : ℤ) = A060493 n

end A060493

/-!
# A060494: a(n) = floor(n^4/64).

The programs for A060494, the canonical program `A060494.P6437633141216939445` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060494 has offset 0).

The definition of A060494 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n^4/64)` (program `A060494.P6437633141216939445`, by `A060494.P6437633141216939445.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060494.P6437633141216939445

`floor(n^4/64)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060494

/-- `floor(n^4/64)` -/
def P6437633141216939445.Spec : Prop :=
  ∀ n, P6437633141216939445.a n = A060494 n

theorem P6437633141216939445.correct : P6437633141216939445.Spec := by
  intro n
  simp only [A060494]

end A060494

/-! ## A060494.P12234994556216921574

`and(-64, n²²)/64`
-/

namespace A060494.P12234994556216921574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-64) ((n ^ 2) ^ 2 : ℤ) : ℚ) / 64

end

end A060494.P12234994556216921574

namespace A060494

/-- `and(-64, n²²)/64` -/
def P12234994556216921574.Spec : Prop :=
  ∀ n, P12234994556216921574.a n = (A060494 n : ℚ)

end A060494

/-! ## A060494.P160028684131319442

`1-ceil((4-A011863(n))/4)`
-/

namespace A060494.P160028684131319442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌈(4 - A011863 n : ℚ) / 4⌉

end

end A060494.P160028684131319442

namespace A060494

/-- `1-ceil((4-A011863(n))/4)` -/
def P160028684131319442.Spec : Prop :=
  ∀ n, P160028684131319442.a n = A060494 n

end A060494

/-! ## A060494.P10610670609535295062

`round((round(A000583(n)/8)-3)/8)`
-/

namespace A060494.P10610670609535295062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway ((A000583 n : ℚ) / 8) - 3 : ℚ) / 8)

end

end A060494.P10610670609535295062

namespace A060494

/-- `round((round(A000583(n)/8)-3)/8)` -/
def P10610670609535295062.Spec : Prop :=
  ∀ n, P10610670609535295062.a n = A060494 n

end A060494

/-! ## A060494.P17713875762929562235

`fp[sqrt(8*sqrt(n+1))]`
-/

namespace A060494.P17713875762929562235
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (8 * Real.sqrt (n + 1 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A060494.P17713875762929562235

namespace A060494

/-- `fp[sqrt(8*sqrt(n+1))]` -/
def P17713875762929562235.Spec : Prop :=
  ∀ n, (P17713875762929562235.a n : ℤ) = A060494 n

end A060494

/-!
# A060495: Each permutation in the list A060117 converted to Site Swap notation, with "zero throws" (fixed elements) replaced with n, the length of siteswap.

The programs for A060495, there is no canonical definition to state claims against.
-/

/-! ## A060495.P10081371241142379053

`A360450(A165070(n+1)*A360673(n))`
-/

namespace A060495.P10081371241142379053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360450 (A165070 (n + 1) * A360673 n).toNat

end

end A060495.P10081371241142379053

/-!
# A060497: a(n) = binomial(2^n, prime(n)).

The programs for A060497, the canonical program `A060497.P16039143058728670058` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060497 has offset 1).

The definition of A060497 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2^(n+1), A000040(n+1))` (program `A060497.P16039143058728670058`, by `A060497.P16039143058728670058.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060497.P16039143058728670058

`C(2^(n+1), A000040(n+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060497

/-- `C(2^(n+1), A000040(n+1))` -/
def P16039143058728670058.Spec : Prop :=
  ∀ n, (P16039143058728670058.a n : ℤ) = A060497 (n + 1)

theorem P16039143058728670058.correct : P16039143058728670058.Spec := by
  intro n
  simp only [A060497, Nat.add_sub_cancel]

end A060497

/-! ## A060497.P3267317983988070090

`record[C(A248692(n+1), n+1)]`
-/

namespace A060497.P3267317983988070090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A248692 (n + 1)).toNat (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060497.P3267317983988070090

namespace A060497

/-- `record[C(A248692(n+1), n+1)]` -/
def P3267317983988070090.Spec : Prop :=
  ∀ n, (P3267317983988070090.a n : ℤ) = A060497 (n + 1)

end A060497

/-! ## A060497.P15928197524683806549

`C(2^(n+1), Δ[A007504(n)])`
-/

namespace A060497.P15928197524683806549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) (f1 (n + 1) - f1 n).toNat

end

end A060497.P15928197524683806549

namespace A060497

/-- `C(2^(n+1), Δ[A007504(n)])` -/
def P15928197524683806549.Spec : Prop :=
  ∀ n, (P15928197524683806549.a n : ℤ) = A060497 (n + 1)

end A060497

/-! ## A060497.P3832361294725399748

`C(2^(n+1), A008578(n+2))`
-/

namespace A060497.P3832361294725399748
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) (A008578 (n + 2)).toNat

end

end A060497.P3832361294725399748

namespace A060497

/-- `C(2^(n+1), A008578(n+2))` -/
def P3832361294725399748.Spec : Prop :=
  ∀ n, (P3832361294725399748.a n : ℤ) = A060497 (n + 1)

end A060497

/-! ## A060497.P8367113940436700659

`C(2^(n+1), ∑[A054541(n+1)])`
-/

namespace A060497.P8367113940436700659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A060497.P8367113940436700659

namespace A060497

/-- `C(2^(n+1), ∑[A054541(n+1)])` -/
def P8367113940436700659.Spec : Prop :=
  ∀ n, (P8367113940436700659.a n : ℤ) = A060497 (n + 1)

end A060497

/-!
# A060498: Each permutation in the list A060117 converted to Site Swap notation, with digits reversed and inverted. "Zero throws" (fixed elements) indicated with 0's.

The programs for A060498, there is no canonical definition to state claims against.
-/

/-! ## A060498.P17032143237591566876

`A060499(A060125(n))`
-/

namespace A060498.P17032143237591566876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060499 (A060125 n).toNat

end

end A060498.P17032143237591566876

/-!
# A060499: Each permutation in the list A060118 converted to Site Swap notation, with digits reversed and inverted. "Zero throws" (fixed elements) indicated with 0's.

The programs for A060499, there is no canonical definition to state claims against.
-/

/-! ## A060499.P8815059374575735888

`A060498(A060125(n))`
-/

namespace A060499.P8815059374575735888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060498 (A060125 n).toNat

end

end A060499.P8815059374575735888

