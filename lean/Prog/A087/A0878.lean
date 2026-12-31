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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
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
import Seq.B000.C050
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.Generated.bitwise_constants_window
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind
import Tactics.Generated.unfold_grind_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.recursion_induction_closers
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A087800: a(n) = 12*a(n-1) - a(n-2), with a(0) = 2 and a(1) = 12.

The programs for A087800, the canonical program `A087800.P4041613005393009252` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087800 has offset 0).

The definition of A087800 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12*a(n-1)-a(n-2)` (program `A087800.P4041613005393009252`, by `A087800.P4041613005393009252.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087800.P11642451437920664903

`ogf((2-12x)/(1-12x+x^2))`
-/

namespace A087800.P11642451437920664903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -12] [1, -12, 1] n

end

end A087800.P11642451437920664903

namespace A087800

/-- `ogf((2-12x)/(1-12x+x^2))` -/
def P11642451437920664903.Spec : Prop :=
  ∀ n, P11642451437920664903.a n = A087800 n

/-- Found by the tactic `generating_function`. -/
theorem P11642451437920664903.correct : P11642451437920664903.Spec := by
  sequence_tactic Tactics.generating_function [A087800] [A087800.P11642451437920664903.a, A087800.P4041613005393009252.a] [] {numerator := [2, -12], denominator := [1, -12, 1], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A087800

/-! ## A087800.P4041613005393009252

`12*a(n-1)-a(n-2)` with `a(0)=2, a(1)=12`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087800

/-- `12*a(n-1)-a(n-2)` -/
def P4041613005393009252.Spec : Prop :=
  ∀ n, P4041613005393009252.a n = A087800 n

theorem P4041613005393009252.correct : P4041613005393009252.Spec := by
  intro n
  simp only [A087800]

end A087800

/-! ## A087800.P14601144892239126426

`2*A023038(n)`
-/

namespace A087800.P14601144892239126426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023038 n

end

end A087800.P14601144892239126426

namespace A087800

/-- `2*A023038(n)` -/
def P14601144892239126426.Spec : Prop :=
  ∀ n, P14601144892239126426.a n = A087800 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14601144892239126426.correct : P14601144892239126426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087800] [A087800.P14601144892239126426.a, A087800.P4041613005393009252.a] [A023038, A023038.P17061182639878964216.a]

end A087800

/-! ## A087800.P4087080295992342167

`(6+sqrt(35))^n+(6-sqrt(35))^n`
-/

namespace A087800.P4087080295992342167
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (6 + Real.sqrt (35 : ℝ)) ^ n + (6 - Real.sqrt (35 : ℝ)) ^ n

end

end A087800.P4087080295992342167

namespace A087800

/-- `(6+sqrt(35))^n+(6-sqrt(35))^n` -/
def P4087080295992342167.Spec : Prop :=
  ∀ n, P4087080295992342167.a n = (A087800 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4087080295992342167.correct : P4087080295992342167.Spec := by
  sequence_tactic Tactics.recursion_induction_closers [A087800] [A087800.P4087080295992342167.a, A087800.P4041613005393009252.a] [] {seeds := 2, shifts := [1, 2], recursive := "canonical", features := ["sqrt"]}

end A087800

/-! ## A087800.P3812902635801960123

`A164826(Δ[n²])`
-/

namespace A087800.P3812902635801960123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164826 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A087800.P3812902635801960123

namespace A087800

/-- `A164826(Δ[n²])` -/
def P3812902635801960123.Spec : Prop :=
  ∀ n, P3812902635801960123.a n = A087800 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3812902635801960123.correct : P3812902635801960123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087800] [A087800.P3812902635801960123.f1, A087800.P3812902635801960123.a, A087800.P4041613005393009252.a] [A164826, A164826.P1287899128571899706.a]

end A087800

/-! ## A087800.P5139211629315115807

`2*A080875(2*n)`
-/

namespace A087800.P5139211629315115807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080875 (2 * n)

end

end A087800.P5139211629315115807

namespace A087800

/-- `2*A080875(2*n)` -/
def P5139211629315115807.Spec : Prop :=
  ∀ n, P5139211629315115807.a n = A087800 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5139211629315115807.correct : P5139211629315115807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087800] [A087800.P5139211629315115807.a, A087800.P4041613005393009252.a] [A080875, A080875.P8987844099769242732.a]

end A087800

/-! ## A087800.P8911378206415657900

`2*(A041058(2*n+1)-A041058(2*n))`
-/

namespace A087800.P8911378206415657900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A041058 (2 * n + 1) - A041058 (2 * n))

end

end A087800.P8911378206415657900

namespace A087800

/-- `2*(A041058(2*n+1)-A041058(2*n))` -/
def P8911378206415657900.Spec : Prop :=
  ∀ n, P8911378206415657900.a n = A087800 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8911378206415657900.correct : P8911378206415657900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087800] [A087800.P8911378206415657900.a, A087800.P4041613005393009252.a] [A041058, A041058.P5739414859851063256.a]

end A087800

/-! ## A087800.P13429843454274139858

`record[A080875(n)+A080875(A237420(n))]`
-/

namespace A087800.P13429843454274139858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080875 n + A080875 (A237420 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087800.P13429843454274139858

namespace A087800

/-- `record[A080875(n)+A080875(A237420(n))]` -/
def P13429843454274139858.Spec : Prop :=
  ∀ n, P13429843454274139858.a n = A087800 n

end A087800

/-!
# A087801: Greatest common divisor of tau(n)+sigma(n) and tau(n)*sigma(n), where tau = A000005 and sigma = A000203.

The programs for A087801, the canonical program `A087801.P5296454190648317197` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087801 has offset 1).

The definition of A087801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087801.P5296454190648317197

`gcd(A000203(n+1)+A000005(n+1), A000203(n+1)*A000005(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087801

/-- `gcd(A000203(n+1)+A000005(n+1), A000203(n+1)*A000005(n+1))` -/
def P5296454190648317197.Spec : Prop :=
  ∀ n, (P5296454190648317197.a n : ℤ) = A087801 (n + 1)

theorem P5296454190648317197.correct : P5296454190648317197.Spec := by
  intro n
  simp only [A087801, Nat.add_sub_cancel]

end A087801

/-! ## A087801.P169841060913151424

`gcd(∑{d}[n+1, #]², ∑{d}[n+1, 1+#])`
-/

namespace A087801.P169841060913151424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd ((∑ d ∈ Nat.divisors (f1 n), d) ^ 2) (∑ d ∈ Nat.divisors (f2 n), (1 + d))

end

end A087801.P169841060913151424

namespace A087801

/-- `gcd(∑{d}[n+1, #]², ∑{d}[n+1, 1+#])` -/
def P169841060913151424.Spec : Prop :=
  ∀ n, (P169841060913151424.a n : ℤ) = A087801 (n + 1)

end A087801

/-! ## A087801.P17539623765556996059

`gcd(∑{d}[n+1, #]², A007503(n+1))`
-/

namespace A087801.P17539623765556996059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((∑ d ∈ Nat.divisors (f1 n), d) ^ 2 : ℕ) : ℤ) (A007503 (n + 1))

end

end A087801.P17539623765556996059

namespace A087801

/-- `gcd(∑{d}[n+1, #]², A007503(n+1))` -/
def P17539623765556996059.Spec : Prop :=
  ∀ n, (P17539623765556996059.a n : ℤ) = A087801 (n + 1)

end A087801

/-! ## A087801.P11476684070391341735

`gcd(∑{d}[n+1, #+1], A064840(n+1))`
-/

namespace A087801.P11476684070391341735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), (d + 1) : ℕ) : ℤ) (A064840 (n + 1))

end

end A087801.P11476684070391341735

namespace A087801

/-- `gcd(∑{d}[n+1, #+1], A064840(n+1))` -/
def P11476684070391341735.Spec : Prop :=
  ∀ n, (P11476684070391341735.a n : ℤ) = A087801 (n + 1)

end A087801

/-! ## A087801.P17993877313917154981

`gcd(A000005(n+1)², ∑{d}[n+1, 1+#])`
-/

namespace A087801.P17993877313917154981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (n + 1) ^ 2) ((∑ d ∈ Nat.divisors (f1 n), (1 + d) : ℕ) : ℤ)

end

end A087801.P17993877313917154981

namespace A087801

/-- `gcd(A000005(n+1)², ∑{d}[n+1, 1+#])` -/
def P17993877313917154981.Spec : Prop :=
  ∀ n, (P17993877313917154981.a n : ℤ) = A087801 (n + 1)

end A087801

/-! ## A087801.P3437445185607657168

`gcd(Δ[A257644(n)], A072861(n+1))`
-/

namespace A087801.P3437445185607657168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A072861 (n + 1))

end

end A087801.P3437445185607657168

namespace A087801

/-- `gcd(Δ[A257644(n)], A072861(n+1))` -/
def P3437445185607657168.Spec : Prop :=
  ∀ n, (P3437445185607657168.a n : ℤ) = A087801 (n + 1)

end A087801

/-! ## A087801.P4065723315645827272

`gcd(A007503(n+1), A035116(n+1))`
-/

namespace A087801.P4065723315645827272
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007503 (n + 1)) (A035116 (n + 1))

end

end A087801.P4065723315645827272

namespace A087801

/-- `gcd(A007503(n+1), A035116(n+1))` -/
def P4065723315645827272.Spec : Prop :=
  ∀ n, (P4065723315645827272.a n : ℤ) = A087801 (n + 1)

end A087801

/-! ## A087801.P3267684479113488007

`gcd(A007503(A000027(n+1)), A064840(n+1))`
-/

namespace A087801.P3267684479113488007
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007503 (A000027 (n + 1)).toNat) (A064840 (n + 1))

end

end A087801.P3267684479113488007

namespace A087801

/-- `gcd(A007503(A000027(n+1)), A064840(n+1))` -/
def P3267684479113488007.Spec : Prop :=
  ∀ n, (P3267684479113488007.a n : ℤ) = A087801 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3267684479113488007.correct : P3267684479113488007.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A087801] [A087801.P3267684479113488007.a, A087801.P5296454190648317197.a] [A000005, A000005.P16091521709108585461.a, A000027, A000027.P10331202704469894836.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007503, A007503.P13484425310514315912.a, A064840, A064840.P1031066778155785146.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A087801

/-!
# A087802: a(n) = Sum_{d|n, d nonprime} mu(d), where mu = A008683.

The programs for A087802, the canonical program `A087802.P6548357305102726181` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087802 has offset 1).

The definition of A087802 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087802.P16556501692909105302

`∑{p}[abs(1-n)+2, C(#, #)]`
-/

namespace A087802.P16556501692909105302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose p p

end

end A087802.P16556501692909105302

namespace A087802

/-- `∑{p}[abs(1-n)+2, C(#, #)]` -/
def P16556501692909105302.Spec : Prop :=
  ∀ n, (P16556501692909105302.a n : ℤ) = A087802 (n + 1)

end A087802

/-! ## A087802.P16087827943263153684

`floor(∑{p}[1+n, root(γ, #)])+1`
-/

namespace A087802.P16087827943263153684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ p ∈ Nat.primeFactors (f1 n), Real.eulerMascheroniConstant ^ (1 / (p : ℝ))⌋ + 1

end

end A087802.P16087827943263153684

namespace A087802

/-- `floor(∑{p}[1+n, root(γ, #)])+1` -/
def P16087827943263153684.Spec : Prop :=
  ∀ n, P16087827943263153684.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P13997645693976592847

`∑{e}[∏{p}[abs(n-1)+2, #], #]`
-/

namespace A087802.P13997645693976592847
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - 1| + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A087802.P13997645693976592847

namespace A087802

/-- `∑{e}[∏{p}[abs(n-1)+2, #], #]` -/
def P13997645693976592847.Spec : Prop :=
  ∀ n, (P13997645693976592847.a n : ℤ) = A087802 (n + 1)

end A087802

/-! ## A087802.P9119580522032301419

`∏{e}[∏{p}[n+1, ceil(root(2, #))], #]`
-/

namespace A087802.P9119580522032301419
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ⌈(2 : ℝ) ^ (1 / (p : ℝ))⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A087802.P9119580522032301419

namespace A087802

/-- `∏{e}[∏{p}[n+1, ceil(root(2, #))], #]` -/
def P9119580522032301419.Spec : Prop :=
  ∀ n, (P9119580522032301419.a n : ℤ) = A087802 (n + 1)

end A087802

/-! ## A087802.P11512017418837679577

`∏{e}[∏{e}[n+1, ceil(root(2, #))], #]`
-/

namespace A087802.P11512017418837679577
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ⌈(2 : ℝ) ^ (1 / (Nat.factorization (f2 n) p : ℝ))⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A087802.P11512017418837679577

namespace A087802

/-- `∏{e}[∏{e}[n+1, ceil(root(2, #))], #]` -/
def P11512017418837679577.Spec : Prop :=
  ∀ n, (P11512017418837679577.a n : ℤ) = A087802 (n + 1)

end A087802

/-! ## A087802.P617563804426017789

`∏{e}[2^∑{e}[∏{p}[n+1, #], #], #]`
-/

namespace A087802.P617563804426017789
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A087802.P617563804426017789

namespace A087802

/-- `∏{e}[2^∑{e}[∏{p}[n+1, #], #], #]` -/
def P617563804426017789.Spec : Prop :=
  ∀ n, (P617563804426017789.a n : ℤ) = A087802 (n + 1)

end A087802

/-! ## A087802.P6548357305102726181

`∑{e}[abs(1-n)+2, #]-∑{e}[n+1, #-1]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087802

/-- `∑{e}[abs(1-n)+2, #]-∑{e}[n+1, #-1]` -/
def P6548357305102726181.Spec : Prop :=
  ∀ n, P6548357305102726181.a n = A087802 (n + 1)

theorem P6548357305102726181.correct : P6548357305102726181.Spec := by
  intro n
  simp only [A087802, Nat.add_sub_cancel]

end A087802

/-! ## A087802.P374427941034771487

`∑{e}[n+1, #]+1-ceil(∑{e}[n+1, #-n/(n+1)])`
-/

namespace A087802.P374427941034771487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + 1 : ℕ) : ℤ) - ⌈∑ p ∈ Nat.primeFactors (f2 n), ((Nat.factorization (f2 n) p : ℚ) - (n : ℚ) / (n + 1 : ℚ))⌉

end

end A087802.P374427941034771487

namespace A087802

/-- `∑{e}[n+1, #]+1-ceil(∑{e}[n+1, #-n/(n+1)])` -/
def P374427941034771487.Spec : Prop :=
  ∀ n, P374427941034771487.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P11472361785170085747

`1+A297155(n+1)`
-/

namespace A087802.P11472361785170085747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A297155 (n + 1)

end

end A087802.P11472361785170085747

namespace A087802

/-- `1+A297155(n+1)` -/
def P11472361785170085747.Spec : Prop :=
  ∀ n, P11472361785170085747.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P17653213203720558953

`A086436(∏{p}[n+1, #])`
-/

namespace A087802.P17653213203720558953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086436 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087802.P17653213203720558953

namespace A087802

/-- `A086436(∏{p}[n+1, #])` -/
def P17653213203720558953.Spec : Prop :=
  ∀ n, P17653213203720558953.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P9670751165946089754

`A163377(∏{p}[n+1, #])`
-/

namespace A087802.P9670751165946089754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163377 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087802.P9670751165946089754

namespace A087802

/-- `A163377(∏{p}[n+1, #])` -/
def P9670751165946089754.Spec : Prop :=
  ∀ n, P9670751165946089754.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P9838923716547311575

`A240231(∏{p}[n+1, #])`
-/

namespace A087802.P9838923716547311575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240231 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087802.P9838923716547311575

namespace A087802

/-- `A240231(∏{p}[n+1, #])` -/
def P9838923716547311575.Spec : Prop :=
  ∀ n, P9838923716547311575.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P13747153933712784015

`∏{e}[A074816(n+1), #]`
-/

namespace A087802.P13747153933712784015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074816 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A087802.P13747153933712784015

namespace A087802

/-- `∏{e}[A074816(n+1), #]` -/
def P13747153933712784015.Spec : Prop :=
  ∀ n, (P13747153933712784015.a n : ℤ) = A087802 (n + 1)

end A087802

/-! ## A087802.P7173945267504973949

`A001221(n+1)+floor(1/(n+1))`
-/

namespace A087802.P7173945267504973949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + ⌊1 / (n + 1 : ℚ)⌋

end

end A087802.P7173945267504973949

namespace A087802

/-- `A001221(n+1)+floor(1/(n+1))` -/
def P7173945267504973949.Spec : Prop :=
  ∀ n, P7173945267504973949.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P13697540744044645785

`A000005(A007875(n+1))`
-/

namespace A087802.P13697540744044645785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A007875 (n + 1)).toNat

end

end A087802.P13697540744044645785

namespace A087802

/-- `A000005(A007875(n+1))` -/
def P13697540744044645785.Spec : Prop :=
  ∀ n, P13697540744044645785.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P16870958480352341537

`A038548(A007875(n+1)²)`
-/

namespace A087802.P16870958480352341537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (A007875 (n + 1) ^ 2).toNat

end

end A087802.P16870958480352341537

namespace A087802

/-- `A038548(A007875(n+1)²)` -/
def P16870958480352341537.Spec : Prop :=
  ∀ n, P16870958480352341537.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P6606953626495637949

`A083399(n+1)+A057428(n)`
-/

namespace A087802.P6606953626495637949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083399 (n + 1) + A057428 n

end

end A087802.P6606953626495637949

namespace A087802

/-- `A083399(n+1)+A057428(n)` -/
def P6606953626495637949.Spec : Prop :=
  ∀ n, P6606953626495637949.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P582676109911157377

`A083399(n+1)-A057427(n)`
-/

namespace A087802.P582676109911157377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083399 (n + 1) - A057427 n

end

end A087802.P582676109911157377

namespace A087802

/-- `A083399(n+1)-A057427(n)` -/
def P582676109911157377.Spec : Prop :=
  ∀ n, P582676109911157377.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P2035468868380297032

`A325765(n)-A055212(n+1)`
-/

namespace A087802.P2035468868380297032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325765 n - A055212 (n + 1)

end

end A087802.P2035468868380297032

namespace A087802

/-- `A325765(n)-A055212(n+1)` -/
def P2035468868380297032.Spec : Prop :=
  ∀ n, P2035468868380297032.a n = A087802 (n + 1)

end A087802

/-! ## A087802.P12360676414619341729

`A229109(n+1)%A327667(n)`
-/

namespace A087802.P12360676414619341729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A229109 (n + 1)) (A327667 n)

end

end A087802.P12360676414619341729

namespace A087802

/-- `A229109(n+1)%A327667(n)` -/
def P12360676414619341729.Spec : Prop :=
  ∀ n, P12360676414619341729.a n = A087802 (n + 1)

end A087802

/-!
# A087803: Number of unlabeled rooted trees with at most n nodes.

The programs for A087803, there is no canonical definition to state claims against.
-/

/-! ## A087803.P16393940438387469583

`∑[∑[A174145(n)]]`
-/

namespace A087803.P16393940438387469583
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174145 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P16393940438387469583

/-! ## A087803.P8761292678688021585

`∑[A000081(1+n)]`
-/

namespace A087803.P8761292678688021585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P8761292678688021585

/-! ## A087803.P13938206003210382414

`∑[A038001(Δ[n²])]`
-/

namespace A087803.P13938206003210382414
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038001 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P13938206003210382414

/-! ## A087803.P332199921251377617

`A255170(n+1)+n`
-/

namespace A087803.P332199921251377617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255170 (n + 1) + (n : ℤ)

end

end A087803.P332199921251377617

/-! ## A087803.P1811758931657886116

`A123467(n)+a(n-1)` with `a(0)=1`
-/

namespace A087803.P1811758931657886116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A123467 n + a (n - 1)

end

end A087803.P1811758931657886116

/-! ## A087803.P15305478516336116566

`∑[A123467(A028310(n))]`
-/

namespace A087803.P15305478516336116566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123467 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P15305478516336116566

/-! ## A087803.P14979641077447431795

`∑[A123467(n+1)]+1-A123467(n+1)`
-/

namespace A087803.P14979641077447431795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123467 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A123467 (n + 1))

end

end A087803.P14979641077447431795

/-! ## A087803.P11659462312048696355

`A173761(n+1)-∑[A002862(n+1)]`
-/

namespace A087803.P11659462312048696355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002862 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173761 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P11659462312048696355

/-! ## A087803.P16359197452358380110

`∑[A055544(n+1)/(n+1)]`
-/

namespace A087803.P16359197452358380110
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055544 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P16359197452358380110

/-! ## A087803.P16272903228889890177

`∑[A095341(n+2)/(n+2)]`
-/

namespace A087803.P16272903228889890177
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A095341 (n + 2) : ℚ) / (n + 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P16272903228889890177

/-! ## A087803.P2704616360925108034

`∑[A339067(∑[n]+1)]`
-/

namespace A087803.P2704616360925108034
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339067 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P2704616360925108034

/-! ## A087803.P7272565514987684236

`∑[A399240(∑[n+2])]`
-/

namespace A087803.P7272565514987684236
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399240 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P7272565514987684236

/-! ## A087803.P9736708379167823979

`∑[A033185(∑[n]+1)]`
-/

namespace A087803.P9736708379167823979
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033185 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P9736708379167823979

/-! ## A087803.P4895424174486481727

`∑[A106236(∑[n]+1)]`
-/

namespace A087803.P4895424174486481727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106236 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P4895424174486481727

/-! ## A087803.P11613552843939657201

`∑[A144018(∑[n]+1)]`
-/

namespace A087803.P11613552843939657201
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144018 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P11613552843939657201

/-! ## A087803.P766033089506250201

`∑[A144963(∑[n+1])]`
-/

namespace A087803.P766033089506250201
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144963 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P766033089506250201

/-! ## A087803.P1073528558895692972

`∑[A375467(∑[n+2])]`
-/

namespace A087803.P1073528558895692972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375467 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P1073528558895692972

/-! ## A087803.P4255098879145350279

`∑[sqrt(A001257(n))]`
-/

namespace A087803.P4255098879145350279
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001257 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P4255098879145350279

/-! ## A087803.P13227336325566463662

`∑[A318753(2*(n+1)²)]`
-/

namespace A087803.P13227336325566463662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318753 (2 * (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P13227336325566463662

/-! ## A087803.P2264192833740261395

`∑[A318757(2*(n+1)²)]`
-/

namespace A087803.P2264192833740261395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318757 (2 * (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087803.P2264192833740261395

/-!
# A087804: Binomial transform of squares of Catalan numbers.

The programs for A087804, there is no canonical definition to state claims against.
-/

/-! ## A087804.P9682227897958027000

`A349088(n)+A004525(A268619(2*n+1))`
-/

namespace A087804.P9682227897958027000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349088 n + A004525 (A268619 (2 * n + 1)).toNat

end

end A087804.P9682227897958027000

/-!
# A087805: Partial sums of b(k) where {b(k)}_{k>=0} = lim_{n->oo} {A080578(k)-2k : k=2^n,2^n+1,2^n+2,...}.

The programs for A087805, there is no canonical definition to state claims against.
-/

/-! ## A087805.P18387379722287622922

`∑[comp[a(floor(n/2))+n]-2*n]` with `a(0)=1`
-/

namespace A087805.P18387379722287622922
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P18387379722287622922

/-! ## A087805.P1717153718023882686

`∑[comp[val(n, 2)-a(n-1)]-2*n]` with `a(0)=1`
-/

namespace A087805.P1717153718023882686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (SequenceMachineLib.valuation n 2 : ℤ) - f2 (n - 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P1717153718023882686

/-! ## A087805.P8421973952799461

`∑[comp[a(n-1)+val(n, 2)]-n-n]` with `a(0)=1`
-/

namespace A087805.P8421973952799461
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + SequenceMachineLib.valuation n 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P8421973952799461

/-! ## A087805.P8205857215717665882

`∑[dr(A169683(n))]`
-/

namespace A087805.P8205857215717665882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A169683 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P8205857215717665882

/-! ## A087805.P6898264596068610214

`∑[dr(record[A322000(n)])]`
-/

namespace A087805.P6898264596068610214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322000 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P6898264596068610214

/-! ## A087805.P4725542435233305246

`A029715(n)-(∑[n]+1)`
-/

namespace A087805.P4725542435233305246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029715 n - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)

end

end A087805.P4725542435233305246

/-! ## A087805.P4316832263047267617

`∑[A007843(n)-n]-1`
-/

namespace A087805.P4316832263047267617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007843 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A087805.P4316832263047267617

/-! ## A087805.P9683830704617252700

`A100661(n)+a(n-1)` with `a(0)=0`
-/

namespace A087805.P9683830704617252700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A100661 n + a (n - 1)

end

end A087805.P9683830704617252700

/-! ## A087805.P7056263370742752260

`∑[comp[A101925(n)]-2*n]`
-/

namespace A087805.P7056263370742752260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P7056263370742752260

/-! ## A087805.P6493596593985166744

`∑[A080578(n+1)-Δ[n²]]`
-/

namespace A087805.P6493596593985166744
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080578 (n + 1) - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087805.P6493596593985166744

/-!
# A087806: Inverse binomial transform of squares of Catalan numbers.

The programs for A087806, there is no canonical definition to state claims against.
-/

/-! ## A087806.P4966363625207526169

`A287707(A097801(n))-A209655(n+1)`
-/

namespace A087806.P4966363625207526169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287707 (A097801 n).toNat - A209655 (n + 1)

end

end A087806.P4966363625207526169

/-! ## A087806.P10168578445160048772

`xor(A008611(A321965(n)), A166387(3*n+4))`
-/

namespace A087806.P10168578445160048772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A008611 (A321965 n).toNat) (A166387 (3 * n + 4))

end

end A087806.P10168578445160048772

/-!
# A087808: a(0) = 0; a(2n) = 2a(n), a(2n+1) = a(n) + 1.

The programs for A087808, the canonical program `A087808.P16247753325195176989` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087808 has offset 0).

The definition of A087808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087808.P16247753325195176989

`A048675(A005940(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A087808

/-- `A048675(A005940(n+1))` -/
def P16247753325195176989.Spec : Prop :=
  ∀ n, P16247753325195176989.a n = A087808 n

theorem P16247753325195176989.correct : P16247753325195176989.Spec := by
  intro n
  simp only [A087808]

end A087808

/-! ## A087808.P3957401416942592045

`(a(floor(n/2))+n%2)*gcd(2, n)` with `a(0)=0`
-/

namespace A087808.P3957401416942592045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊(n : ℚ) / 2⌋.toNat + n % 2) * Nat.gcd 2 n

end

end A087808.P3957401416942592045

namespace A087808

/-- `(a(floor(n/2))+n%2)*gcd(2, n)` -/
def P3957401416942592045.Spec : Prop :=
  ∀ n, (P3957401416942592045.a n : ℤ) = A087808 n

end A087808

/-! ## A087808.P11115105869714529635

`(a(floor(n/2))+n%2)*A040001(n)` with `a(0)=0`
-/

namespace A087808.P11115105869714529635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℤ)) * A040001 n

end

end A087808.P11115105869714529635

namespace A087808

/-- `(a(floor(n/2))+n%2)*A040001(n)` -/
def P11115105869714529635.Spec : Prop :=
  ∀ n, P11115105869714529635.a n = A087808 n

end A087808

/-! ## A087808.P11766406733639710764

`A135542(2*n+1)-A080100(n)`
-/

namespace A087808.P11766406733639710764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135542 (2 * n + 1) - A080100 n

end

end A087808.P11766406733639710764

namespace A087808

/-- `A135542(2*n+1)-A080100(n)` -/
def P11766406733639710764.Spec : Prop :=
  ∀ n, P11766406733639710764.a n = A087808 n

end A087808

/-! ## A087808.P12835423409232858206

`A086845(2*(n+1))-(A086845(2*n+1)+1)`
-/

namespace A087808.P12835423409232858206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086845 (2 * (n + 1)) - (A086845 (2 * n + 1) + 1)

end

end A087808.P12835423409232858206

namespace A087808

/-- `A086845(2*(n+1))-(A086845(2*n+1)+1)` -/
def P12835423409232858206.Spec : Prop :=
  ∀ n, P12835423409232858206.a n = A087808 n

end A087808

/-! ## A087808.P449244965170065544

`A135529(A054429(2*n+1))-1`
-/

namespace A087808.P449244965170065544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135529 (A054429 (2 * n + 1)).toNat - 1

end

end A087808.P449244965170065544

namespace A087808

/-- `A135529(A054429(2*n+1))-1` -/
def P449244965170065544.Spec : Prop :=
  ∀ n, P449244965170065544.a n = A087808 n

end A087808

/-! ## A087808.P1311127021782096853

`A135529(A115304(2*n+1))-1`
-/

namespace A087808.P1311127021782096853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135529 (A115304 (2 * n + 1)).toNat - 1

end

end A087808.P1311127021782096853

namespace A087808

/-- `A135529(A115304(2*n+1))-1` -/
def P1311127021782096853.Spec : Prop :=
  ∀ n, P1311127021782096853.a n = A087808 n

end A087808

/-! ## A087808.P5814484428600823047

`A135529(A117120(2*n+1))-1`
-/

namespace A087808.P5814484428600823047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135529 (A117120 (2 * n + 1)).toNat - 1

end

end A087808.P5814484428600823047

namespace A087808

/-- `A135529(A117120(2*n+1))-1` -/
def P5814484428600823047.Spec : Prop :=
  ∀ n, P5814484428600823047.a n = A087808 n

end A087808

/-! ## A087808.P3536777460519494530

`A135529(A010078(n+1))-A080100(n)`
-/

namespace A087808.P3536777460519494530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135529 (A010078 (n + 1)).toNat - A080100 n

end

end A087808.P3536777460519494530

namespace A087808

/-- `A135529(A010078(n+1))-A080100(n)` -/
def P3536777460519494530.Spec : Prop :=
  ∀ n, P3536777460519494530.a n = A087808 n

end A087808

/-! ## A087808.P4653560049780555011

`A135529(A010078(n+1))-A048896(A054429(n+1))`
-/

namespace A087808.P4653560049780555011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135529 (A010078 (n + 1)).toNat - A048896 (A054429 (n + 1)).toNat

end

end A087808.P4653560049780555011

namespace A087808

/-- `A135529(A010078(n+1))-A048896(A054429(n+1))` -/
def P4653560049780555011.Spec : Prop :=
  ∀ n, P4653560049780555011.a n = A087808 n

end A087808

/-! ## A087808.P18190768477476421850

`n-A323905(A324641(n+1)-A324640(n+1))`
-/

namespace A087808.P18190768477476421850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A323905 (A324641 (n + 1) - A324640 (n + 1)).toNat

end

end A087808.P18190768477476421850

namespace A087808

/-- `n-A323905(A324641(n+1)-A324640(n+1))` -/
def P18190768477476421850.Spec : Prop :=
  ∀ n, P18190768477476421850.a n = A087808 n

end A087808

/-! ## A087808.P12713236252329777549

`A275728(A276082(n))`
-/

namespace A087808.P12713236252329777549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275728 (A276082 n).toNat

end

end A087808.P12713236252329777549

namespace A087808

/-- `A275728(A276082(n))` -/
def P12713236252329777549.Spec : Prop :=
  ∀ n, P12713236252329777549.a n = A087808 n

end A087808

/-! ## A087808.P12305243298332933447

`A275729(A276083(n))`
-/

namespace A087808.P12305243298332933447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275729 (A276083 n).toNat

end

end A087808.P12305243298332933447

namespace A087808

/-- `A275729(A276083(n))` -/
def P12305243298332933447.Spec : Prop :=
  ∀ n, P12305243298332933447.a n = A087808 n

end A087808

/-! ## A087808.P17987352283081118063

`∑{d}[A005940(n+1), A297108(#)]`
-/

namespace A087808.P17987352283081118063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A297108 d

end

end A087808.P17987352283081118063

namespace A087808

/-- `∑{d}[A005940(n+1), A297108(#)]` -/
def P17987352283081118063.Spec : Prop :=
  ∀ n, P17987352283081118063.a n = A087808 n

end A087808

/-!
# A087809: Number of triangulations (by Euclidean triangles) having 3+3n vertices of a triangle with each side subdivided by n additional points.

The programs for A087809, the canonical program `A087809.P10650941775456812475` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087809 has offset 0).

The definition of A087809 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087809.P10650941775456812475

`A047098(n)+A321957(n)/2`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087809

/-- `A047098(n)+A321957(n)/2` -/
def P10650941775456812475.Spec : Prop :=
  ∀ n, P10650941775456812475.a n = (A087809 n : ℚ)

end A087809

/-! ## A087809.P2190919877212991699

`A395602(∑[n+1]+3)`
-/

namespace A087809.P2190919877212991699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395602 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A087809.P2190919877212991699

namespace A087809

/-- `A395602(∑[n+1]+3)` -/
def P2190919877212991699.Spec : Prop :=
  ∀ n, P2190919877212991699.a n = A087809 n

end A087809

/-!
# A087810: First differences of A029931.

The programs for A087810, the canonical program `A087810.P12669525733709205709` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087810 has offset 1).

The definition of A087810 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087810.P12669525733709205709

`1-val(n+1, 2)*(val(n+1, 2)-1)/2`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087810

/-- `1-val(n+1, 2)*(val(n+1, 2)-1)/2` -/
def P12669525733709205709.Spec : Prop :=
  ∀ n, P12669525733709205709.a n = (A087810 (n + 1) : ℚ)

end A087810

/-! ## A087810.P18127970251137619728

`1-C(val(1+n, 2), 2)`
-/

namespace A087810.P18127970251137619728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (SequenceMachineLib.valuation (1 + n) 2) 2 : ℤ)

end

end A087810.P18127970251137619728

namespace A087810

/-- `1-C(val(1+n, 2), 2)` -/
def P18127970251137619728.Spec : Prop :=
  ∀ n, P18127970251137619728.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P3704480094819176923

`1-C(floor(log2(xor(n, n+1))), 2)`
-/

namespace A087810.P3704480094819176923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (Nat.log 2 (Nat.xor n (n + 1))) 2 : ℤ)

end

end A087810.P3704480094819176923

namespace A087810

/-- `1-C(floor(log2(xor(n, n+1))), 2)` -/
def P3704480094819176923.Spec : Prop :=
  ∀ n, P3704480094819176923.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P4137833454196217208

`1-C(val(Δ[∑[n]²], 2)/3, 2)`
-/

namespace A087810.P4137833454196217208
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (SequenceMachineLib.roundAway ((SequenceMachineLib.valuation ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2 : ℚ) / 3)).toNat 2 : ℤ)

end

end A087810.P4137833454196217208

namespace A087810

/-- `1-C(val(Δ[∑[n]²], 2)/3, 2)` -/
def P4137833454196217208.Spec : Prop :=
  ∀ n, P4137833454196217208.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P6573529838384593837

`1-C(log2(xor(n, or(n, n+1))), 2)`
-/

namespace A087810.P6573529838384593837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (SequenceMachineLib.roundAway (Real.logb 2 (Nat.xor n (Nat.lor n (n + 1)) : ℝ))).toNat 2 : ℤ)

end

end A087810.P6573529838384593837

namespace A087810

/-- `1-C(log2(xor(n, or(n, n+1))), 2)` -/
def P6573529838384593837.Spec : Prop :=
  ∀ n, P6573529838384593837.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P3579314663551939557

`1-C(∑{e}[or(n, n+1)-n, #], 2)`
-/

namespace A087810.P3579314663551939557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p) 2 : ℤ)

end

end A087810.P3579314663551939557

namespace A087810

/-- `1-C(∑{e}[or(n, n+1)-n, #], 2)` -/
def P3579314663551939557.Spec : Prop :=
  ∀ n, P3579314663551939557.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P8316608894836303070

`log2(ratio[2*a(n-gcd(floor(n/2), a(n-1)))])` with `a(0)=1`
-/

namespace A087810.P8316608894836303070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - Int.gcd ⌊(n : ℚ) / 2⌋ (f1 (n - 1) : ℤ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)

end

end A087810.P8316608894836303070

namespace A087810

/-- `log2(ratio[2*a(n-gcd(floor(n/2), a(n-1)))])` -/
def P8316608894836303070.Spec : Prop :=
  ∀ n, P8316608894836303070.a n = (A087810 (n + 1) : ℝ)

end A087810

/-! ## A087810.P9358439121984895808

`Δ[A029931(n)]`
-/

namespace A087810.P9358439121984895808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087810.P9358439121984895808

namespace A087810

/-- `Δ[A029931(n)]` -/
def P9358439121984895808.Spec : Prop :=
  ∀ n, P9358439121984895808.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P16256338161176557786

`A080956(val(n+1, 2))`
-/

namespace A087810.P16256338161176557786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080956 (SequenceMachineLib.valuation (n + 1) 2)

end

end A087810.P16256338161176557786

namespace A087810

/-- `A080956(val(n+1, 2))` -/
def P16256338161176557786.Spec : Prop :=
  ∀ n, P16256338161176557786.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P13733682446840970426

`1-A161680(val(n+1, 2))`
-/

namespace A087810.P13733682446840970426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A161680 (SequenceMachineLib.valuation (n + 1) 2)

end

end A087810.P13733682446840970426

namespace A087810

/-- `1-A161680(val(n+1, 2))` -/
def P13733682446840970426.Spec : Prop :=
  ∀ n, P13733682446840970426.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P5008418721238832956

`1-C(A007814(n+1), 2)`
-/

namespace A087810.P5008418721238832956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (A007814 (n + 1)).toNat 2 : ℤ)

end

end A087810.P5008418721238832956

namespace A087810

/-- `1-C(A007814(n+1), 2)` -/
def P5008418721238832956.Spec : Prop :=
  ∀ n, P5008418721238832956.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P6846472255893394600

`1-C(1-Δ[A000120(n)], 2)`
-/

namespace A087810.P6846472255893394600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (1 - (f1 (n + 1) - f1 n)).toNat 2 : ℤ)

end

end A087810.P6846472255893394600

namespace A087810

/-- `1-C(1-Δ[A000120(n)], 2)` -/
def P6846472255893394600.Spec : Prop :=
  ∀ n, P6846472255893394600.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P17462663962194686834

`∑{d}[A006519(n+1), 1-log2(#)]`
-/

namespace A087810.P17462663962194686834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (1 - Real.logb 2 (d : ℝ))

end

end A087810.P17462663962194686834

namespace A087810

/-- `∑{d}[A006519(n+1), 1-log2(#)]` -/
def P17462663962194686834.Spec : Prop :=
  ∀ n, P17462663962194686834.a n = (A087810 (n + 1) : ℝ)

end A087810

/-! ## A087810.P6985583127143008739

`val(n+1, 2)+1-A000217(val(n+1, 2))`
-/

namespace A087810.P6985583127143008739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ) - A000217 (SequenceMachineLib.valuation (n + 1) 2)

end

end A087810.P6985583127143008739

namespace A087810

/-- `val(n+1, 2)+1-A000217(val(n+1, 2))` -/
def P6985583127143008739.Spec : Prop :=
  ∀ n, P6985583127143008739.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P4062260560351614096

`A288571(A006519(n+1))`
-/

namespace A087810.P4062260560351614096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288571 (A006519 (n + 1)).toNat

end

end A087810.P4062260560351614096

namespace A087810

/-- `A288571(A006519(n+1))` -/
def P4062260560351614096.Spec : Prop :=
  ∀ n, P4062260560351614096.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P13211046971328735515

`A317301(A037227(n+1))`
-/

namespace A087810.P13211046971328735515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317301 (A037227 (n + 1)).toNat

end

end A087810.P13211046971328735515

namespace A087810

/-- `A317301(A037227(n+1))` -/
def P13211046971328735515.Spec : Prop :=
  ∀ n, P13211046971328735515.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P5225927159691960106

`A302764(A115364(n+1))`
-/

namespace A087810.P5225927159691960106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302764 (A115364 (n + 1)).toNat

end

end A087810.P5225927159691960106

namespace A087810

/-- `A302764(A115364(n+1))` -/
def P5225927159691960106.Spec : Prop :=
  ∀ n, P5225927159691960106.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P5668969600571325423

`1-A073642(A135481(n))`
-/

namespace A087810.P5668969600571325423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A073642 (A135481 n).toNat

end

end A087810.P5668969600571325423

namespace A087810

/-- `1-A073642(A135481(n))` -/
def P5668969600571325423.Spec : Prop :=
  ∀ n, P5668969600571325423.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P10635899018878833872

`1-A161680(A007814(n+1))`
-/

namespace A087810.P10635899018878833872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A161680 (A007814 (n + 1)).toNat

end

end A087810.P10635899018878833872

namespace A087810

/-- `1-A161680(A007814(n+1))` -/
def P10635899018878833872.Spec : Prop :=
  ∀ n, P10635899018878833872.a n = A087810 (n + 1)

end A087810

/-! ## A087810.P11553642853389131491

`A029931(n+1)-A029931(n)`
-/

namespace A087810.P11553642853389131491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (n + 1) - A029931 n

end

end A087810.P11553642853389131491

namespace A087810

/-- `A029931(n+1)-A029931(n)` -/
def P11553642853389131491.Spec : Prop :=
  ∀ n, P11553642853389131491.a n = A087810 (n + 1)

end A087810

/-!
# A087811: Numbers k such that ceiling(sqrt(k)) divides k.

The programs for A087811, the canonical program `A087811.P8717670463538044569` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087811 has offset 1).

The definition of A087811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087811.P4640261921716287231

`ogf(1/(1-2x+2x^3-x^4))`
-/

namespace A087811.P4640261921716287231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 0, 2, -1] n

end

end A087811.P4640261921716287231

namespace A087811

/-- `ogf(1/(1-2x+2x^3-x^4))` -/
def P4640261921716287231.Spec : Prop :=
  ∀ n, P4640261921716287231.a n = A087811 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4640261921716287231.correct : P4640261921716287231.Spec := by
  sequence_tactic Tactics.common_recurrence [A087811] [A087811.P4640261921716287231.a, A087811.P8717670463538044569.a] [A024206, A024206.P13826433172157804129.a] {expansion := "program", numerator := [1], denominator := [1, -2, 0, 2, -1], common := [1, -2, 0, 2, -1], part := [1, -2, 0, 2, -1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 1, 1, -1], [1, -2, 0, 2, -1], [1], 1, 1, []]]}

end A087811

/-! ## A087811.P10513504119330654778

`n+1+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A087811.P10513504119330654778
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  n + 1 + a (n - 2)

end

end A087811.P10513504119330654778

namespace A087811

/-- `n+1+a(n-2)` -/
def P10513504119330654778.Spec : Prop :=
  ∀ n, (P10513504119330654778.a n : ℤ) = A087811 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10513504119330654778.correct : P10513504119330654778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087811] [A087811.P10513504119330654778.a, A087811.P8717670463538044569.a] [A024206, A024206.P13826433172157804129.a]

end A087811

/-! ## A087811.P4113704964600036807

`(C(n+3, 2)-floor((n+3)/2))/2`
-/

namespace A087811.P4113704964600036807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 3) 2 : ℤ) - ⌊(n + 3 : ℚ) / 2⌋ : ℚ) / 2

end

end A087811.P4113704964600036807

namespace A087811

/-- `(C(n+3, 2)-floor((n+3)/2))/2` -/
def P4113704964600036807.Spec : Prop :=
  ∀ n, P4113704964600036807.a n = (A087811 (n + 1) : ℚ)

end A087811

/-! ## A087811.P2744205446144960091

`((n+1)*(n+3)+(n+1)%2)/4`
-/

namespace A087811.P2744205446144960091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 3) + (n + 1) % 2 : ℕ) : ℚ) / 4

end

end A087811.P2744205446144960091

namespace A087811

/-- `((n+1)*(n+3)+(n+1)%2)/4` -/
def P2744205446144960091.Spec : Prop :=
  ∀ n, P2744205446144960091.a n = (A087811 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2744205446144960091.correct : P2744205446144960091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087811] [A087811.P2744205446144960091.a, A087811.P8717670463538044569.a] [A024206, A024206.P13826433172157804129.a]

end A087811

/-! ## A087811.P6175065777300227528

`(2*(n+1)*(n+3)-(-1)^(n+1)+1)/8`
-/

namespace A087811.P6175065777300227528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) * (n + 3) : ℤ) - (-1) ^ (n + 1) + 1 : ℚ) / 8

end

end A087811.P6175065777300227528

namespace A087811

/-- `(2*(n+1)*(n+3)-(-1)^(n+1)+1)/8` -/
def P6175065777300227528.Spec : Prop :=
  ∀ n, P6175065777300227528.a n = (A087811 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6175065777300227528.correct : P6175065777300227528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087811] [A087811.P6175065777300227528.a, A087811.P8717670463538044569.a] [A024206, A024206.P13826433172157804129.a]

end A087811

/-! ## A087811.P8717670463538044569

`A024206(n+1)+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087811

/-- `A024206(n+1)+1` -/
def P8717670463538044569.Spec : Prop :=
  ∀ n, P8717670463538044569.a n = A087811 (n + 1)

theorem P8717670463538044569.correct : P8717670463538044569.Spec := by
  intro n
  simp only [A087811, Nat.add_sub_cancel]

end A087811

/-! ## A087811.P11928428614487910699

`A002620(n+2)`
-/

namespace A087811.P11928428614487910699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 2)

end

end A087811.P11928428614487910699

namespace A087811

/-- `A002620(n+2)` -/
def P11928428614487910699.Spec : Prop :=
  ∀ n, P11928428614487910699.a n = A087811 (n + 1)

end A087811

/-! ## A087811.P4102266469628591030

`∑[∑[log2(gcd(2, n))]]`
-/

namespace A087811.P4102266469628591030
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087811.P4102266469628591030

namespace A087811

/-- `∑[∑[log2(gcd(2, n))]]` -/
def P4102266469628591030.Spec : Prop :=
  ∀ n, P4102266469628591030.a n = (A087811 (n + 1) : ℝ)

end A087811

/-! ## A087811.P12186963126805789355

`round(∑[∑[cos(n)²]])`
-/

namespace A087811.P12186963126805789355
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (n : ℝ) ^ 2

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087811.P12186963126805789355

namespace A087811

/-- `round(∑[∑[cos(n)²]])` -/
def P12186963126805789355.Spec : Prop :=
  ∀ n, P12186963126805789355.a n = A087811 (n + 1)

end A087811

/-! ## A087811.P10306731128026138376

`∑[∑[(n+1)%2]]`
-/

namespace A087811.P10306731128026138376
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087811.P10306731128026138376

namespace A087811

/-- `∑[∑[(n+1)%2]]` -/
def P10306731128026138376.Spec : Prop :=
  ∀ n, (P10306731128026138376.a n : ℤ) = A087811 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10306731128026138376.correct : P10306731128026138376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087811] [A087811.P10306731128026138376.f2, A087811.P10306731128026138376.f1, A087811.P10306731128026138376.a, A087811.P8717670463538044569.a] [A024206, A024206.P13826433172157804129.a]

end A087811

/-! ## A087811.P2268408884704781884

`∑[∑[1-n%2]]`
-/

namespace A087811.P2268408884704781884
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087811.P2268408884704781884

namespace A087811

/-- `∑[∑[1-n%2]]` -/
def P2268408884704781884.Spec : Prop :=
  ∀ n, P2268408884704781884.a n = A087811 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2268408884704781884.correct : P2268408884704781884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087811] [A087811.P2268408884704781884.f2, A087811.P2268408884704781884.f1, A087811.P2268408884704781884.a, A087811.P8717670463538044569.a] [A024206, A024206.P13826433172157804129.a]

end A087811

/-! ## A087811.P8054675650607361217

`∑[∑[and(1, n+1)]]`
-/

namespace A087811.P8054675650607361217
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087811.P8054675650607361217

namespace A087811

/-- `∑[∑[and(1, n+1)]]` -/
def P8054675650607361217.Spec : Prop :=
  ∀ n, (P8054675650607361217.a n : ℤ) = A087811 (n + 1)

end A087811

/-! ## A087811.P1376144384259002738

`∑[∑[1-and(1, n)]]`
-/

namespace A087811.P1376144384259002738
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land 1 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087811.P1376144384259002738

namespace A087811

/-- `∑[∑[1-and(1, n)]]` -/
def P1376144384259002738.Spec : Prop :=
  ∀ n, P1376144384259002738.a n = A087811 (n + 1)

end A087811

/-! ## A087811.P16938769877253122081

`floor(cosh(log(n+2))²)`
-/

namespace A087811.P16938769877253122081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log (n + 2 : ℝ)) ^ 2⌋

end

end A087811.P16938769877253122081

namespace A087811

/-- `floor(cosh(log(n+2))²)` -/
def P16938769877253122081.Spec : Prop :=
  ∀ n, P16938769877253122081.a n = A087811 (n + 1)

end A087811

/-! ## A087811.P2081378640197307721

`ceil(sinh(log(n+2))²)`
-/

namespace A087811.P2081378640197307721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sinh (Real.log (n + 2 : ℝ)) ^ 2⌉

end

end A087811.P2081378640197307721

namespace A087811

/-- `ceil(sinh(log(n+2))²)` -/
def P2081378640197307721.Spec : Prop :=
  ∀ n, P2081378640197307721.a n = A087811 (n + 1)

end A087811

/-! ## A087811.P838685354294530973

`round(sinh(log(n+2))²)`
-/

namespace A087811.P838685354294530973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (Real.log (n + 2 : ℝ)) ^ 2)

end

end A087811.P838685354294530973

namespace A087811

/-- `round(sinh(log(n+2))²)` -/
def P838685354294530973.Spec : Prop :=
  ∀ n, P838685354294530973.a n = A087811 (n + 1)

end A087811

/-! ## A087811.P15836461695635754347

`∑[∑[char[∑[and(2, n)]]]]`
-/

namespace A087811.P15836461695635754347
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n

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

end A087811.P15836461695635754347

namespace A087811

/-- `∑[∑[char[∑[and(2, n)]]]]` -/
def P15836461695635754347.Spec : Prop :=
  ∀ n, (P15836461695635754347.a n : ℤ) = A087811 (n + 1)

end A087811

/-! ## A087811.P17708886655600614637

`∑[or(1, n)+1]/2`
-/

namespace A087811.P17708886655600614637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A087811.P17708886655600614637

namespace A087811

/-- `∑[or(1, n)+1]/2` -/
def P17708886655600614637.Spec : Prop :=
  ∀ n, P17708886655600614637.a n = (A087811 (n + 1) : ℚ)

end A087811

/-! ## A087811.P15697416205279878749

`record[floor((1-n/2)²)]`
-/

namespace A087811.P15697416205279878749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 - (n : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087811.P15697416205279878749

namespace A087811

/-- `record[floor((1-n/2)²)]` -/
def P15697416205279878749.Spec : Prop :=
  ∀ n, P15697416205279878749.a n = A087811 (n + 1)

end A087811

/-!
# A087812: Sum of MoebiusMu for numbers between n and 2n inclusive.

The programs for A087812, the canonical program `A087812.P9290405347029471729` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087812 has offset 1).

The definition of A087812 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087812.P9290405347029471729

`A063473(n+1)-A002321(or(1, n))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A087812

/-- `A063473(n+1)-A002321(or(1, n))` -/
def P9290405347029471729.Spec : Prop :=
  ∀ n, P9290405347029471729.a n = A087812 (n + 1)

theorem P9290405347029471729.correct : P9290405347029471729.Spec := by
  intro n
  simp only [A087812, Nat.add_sub_cancel]

end A087812

/-! ## A087812.P11214878255795841937

`A063473(n+1)-A063473(A008619(n))`
-/

namespace A087812.P11214878255795841937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063473 (n + 1) - A063473 (A008619 n).toNat

end

end A087812.P11214878255795841937

namespace A087812

/-- `A063473(n+1)-A063473(A008619(n))` -/
def P11214878255795841937.Spec : Prop :=
  ∀ n, P11214878255795841937.a n = A087812 (n + 1)

end A087812

/-! ## A087812.P11888700698164621660

`A063473(n+1)-A002321(A109613(n))`
-/

namespace A087812.P11888700698164621660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063473 (n + 1) - A002321 (A109613 n).toNat

end

end A087812.P11888700698164621660

namespace A087812

/-- `A063473(n+1)-A002321(A109613(n))` -/
def P11888700698164621660.Spec : Prop :=
  ∀ n, P11888700698164621660.a n = A087812 (n + 1)

end A087812

/-! ## A087812.P2941777492608297553

`A063473(n+1)-A063473(A004526(n)+1)`
-/

namespace A087812.P2941777492608297553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063473 (n + 1) - A063473 (A004526 n + 1).toNat

end

end A087812.P2941777492608297553

namespace A087812

/-- `A063473(n+1)-A063473(A004526(n)+1)` -/
def P2941777492608297553.Spec : Prop :=
  ∀ n, P2941777492608297553.a n = A087812 (n + 1)

end A087812

/-! ## A087812.P3386732123782962914

`A002321(Δ[n²])-A002321(or(1, n))`
-/

namespace A087812.P3386732123782962914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A002321 (Nat.lor 1 n)

end

end A087812.P3386732123782962914

namespace A087812

/-- `A002321(Δ[n²])-A002321(or(1, n))` -/
def P3386732123782962914.Spec : Prop :=
  ∀ n, P3386732123782962914.a n = A087812 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3386732123782962914.correct : P3386732123782962914.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A087812] [A087812.P3386732123782962914.f1, A087812.P3386732123782962914.a, A087812.P9290405347029471729.a] [A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A063473, A063473.P11387380042524476190.f1, A063473.P11387380042524476190.a, A181587, A181587.P3009405554724561704.a, A000035, A000035.P2023072528413494694.a]

end A087812

/-! ## A087812.P7660233126270278327

`A092149(2*(n+1))+A008683(n+1)`
-/

namespace A087812.P7660233126270278327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092149 (2 * (n + 1)) + A008683 (n + 1)

end

end A087812.P7660233126270278327

namespace A087812

/-- `A092149(2*(n+1))+A008683(n+1)` -/
def P7660233126270278327.Spec : Prop :=
  ∀ n, P7660233126270278327.a n = A087812 (n + 1)

end A087812

/-! ## A087812.P17433783294643942608

`A092149(2*(n+1))-A092152(2*(n+1))`
-/

namespace A087812.P17433783294643942608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092149 (2 * (n + 1)) - A092152 (2 * (n + 1))

end

end A087812.P17433783294643942608

namespace A087812

/-- `A092149(2*(n+1))-A092152(2*(n+1))` -/
def P17433783294643942608.Spec : Prop :=
  ∀ n, P17433783294643942608.a n = A087812 (n + 1)

end A087812

/-! ## A087812.P18185481637663543591

`A002321(2*(n+1))-A002321(abs(1-n)+1)`
-/

namespace A087812.P18185481637663543591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 (2 * (n + 1)) - A002321 (|1 - (n : ℤ)| + 1).toNat

end

end A087812.P18185481637663543591

namespace A087812

/-- `A002321(2*(n+1))-A002321(abs(1-n)+1)` -/
def P18185481637663543591.Spec : Prop :=
  ∀ n, P18185481637663543591.a n = A087812 (n + 1)

end A087812

/-! ## A087812.P3213359955488806576

`A143158(2*(n+1)²)`
-/

namespace A087812.P3213359955488806576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143158 (2 * (n + 1) ^ 2)

end

end A087812.P3213359955488806576

namespace A087812

/-- `A143158(2*(n+1)²)` -/
def P3213359955488806576.Spec : Prop :=
  ∀ n, P3213359955488806576.a n = A087812 (n + 1)

end A087812

/-!
# A087813: (1/p)*(binomial(2p,p)-2^p) as p runs through the primes.

The programs for A087813, there is no canonical definition to state claims against.
-/

/-! ## A087813.P9915982259181047914

`A006173(Δ[A007504(n)])`
-/

namespace A087813.P9915982259181047914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006173 (f1 (n + 1) - f1 n).toNat

end

end A087813.P9915982259181047914

/-!
# A087815: Terms in A087816 that occur in a run of length more than 1.

The programs for A087815, the canonical program `A087815.P6129495822813010095` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087815 has offset 1).

The definition of A087815 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087815.P3990031025161917303

`lt[0, A209641(n)%4]`
-/

namespace A087815.P3990031025161917303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209641 n) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A087815.P3990031025161917303

namespace A087815

/-- `lt[0, A209641(n)%4]` -/
def P3990031025161917303.Spec : Prop :=
  ∀ n, (P3990031025161917303.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P14552853544539317913

`∑[A265332(floor(acot(n)+n))]`
-/

namespace A087815.P14552853544539317913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087815.P14552853544539317913

namespace A087815

/-- `∑[A265332(floor(acot(n)+n))]` -/
def P14552853544539317913.Spec : Prop :=
  ∀ n, P14552853544539317913.a n = A087815 (n + 1)

end A087815

/-! ## A087815.P6129495822813010095

`a(A080677(n)-1)+n` with `a(0)=1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087815

/-- `a(A080677(n)-1)+n` -/
def P6129495822813010095.Spec : Prop :=
  ∀ n, (P6129495822813010095.a n : ℤ) = A087815 (n + 1)

theorem P6129495822813010095.correct : P6129495822813010095.Spec := by
  intro n
  simp only [A087815, Nat.add_sub_cancel]

end A087815

/-! ## A087815.P15581427810343201340

`A265332(n)+a(n-1)` with `a(0)=1`
-/

namespace A087815.P15581427810343201340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A265332 n + a (n - 1)

end

end A087815.P15581427810343201340

namespace A087815

/-- `A265332(n)+a(n-1)` -/
def P15581427810343201340.Spec : Prop :=
  ∀ n, P15581427810343201340.a n = A087815 (n + 1)

end A087815

/-! ## A087815.P17841773534091092650

`A051135(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A087815.P17841773534091092650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A051135 n + a (n - 1)

end

end A087815.P17841773534091092650

namespace A087815

/-- `A051135(n)+a(n-1)` -/
def P17841773534091092650.Spec : Prop :=
  ∀ n, P17841773534091092650.a n = A087815 (n + 1)

end A087815

/-! ## A087815.P9724598802562007890

`A188163(n+1)+A057428(n)`
-/

namespace A087815.P9724598802562007890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188163 (n + 1) + A057428 n

end

end A087815.P9724598802562007890

namespace A087815

/-- `A188163(n+1)+A057428(n)` -/
def P9724598802562007890.Spec : Prop :=
  ∀ n, P9724598802562007890.a n = A087815 (n + 1)

end A087815

/-! ## A087815.P17418863821331511858

`A188163(n+1)-A057427(n)`
-/

namespace A087815.P17418863821331511858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188163 (n + 1) - A057427 n

end

end A087815.P17418863821331511858

namespace A087815

/-- `A188163(n+1)-A057427(n)` -/
def P17418863821331511858.Spec : Prop :=
  ∀ n, P17418863821331511858.a n = A087815 (n + 1)

end A087815

/-! ## A087815.P10126997245835365914

`A266412(2*(n+1))-1`
-/

namespace A087815.P10126997245835365914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266412 (2 * (n + 1)) - 1

end

end A087815.P10126997245835365914

namespace A087815

/-- `A266412(2*(n+1))-1` -/
def P10126997245835365914.Spec : Prop :=
  ∀ n, P10126997245835365914.a n = A087815 (n + 1)

end A087815

/-! ## A087815.P17019571714415946333

`eq[1, A265754(n+1)]+1`
-/

namespace A087815.P17019571714415946333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265754 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A087815.P17019571714415946333

namespace A087815

/-- `eq[1, A265754(n+1)]+1` -/
def P17019571714415946333.Spec : Prop :=
  ∀ n, (P17019571714415946333.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P3007309811730735725

`eq[A141044(n), A265332(n+1)]`
-/

namespace A087815.P3007309811730735725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087815.P3007309811730735725

namespace A087815

/-- `eq[A141044(n), A265332(n+1)]` -/
def P3007309811730735725.Spec : Prop :=
  ∀ n, (P3007309811730735725.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P7770146861863288222

`eq[A051135(n+1), A373565(n)]`
-/

namespace A087815.P7770146861863288222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087815.P7770146861863288222

namespace A087815

/-- `eq[A051135(n+1), A373565(n)]` -/
def P7770146861863288222.Spec : Prop :=
  ∀ n, (P7770146861863288222.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P10439359275444687631

`eq[A265332(n+1), A297382(n+1)]`
-/

namespace A087815.P10439359275444687631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297382 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087815.P10439359275444687631

namespace A087815

/-- `eq[A265332(n+1), A297382(n+1)]` -/
def P10439359275444687631.Spec : Prop :=
  ∀ n, (P10439359275444687631.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P4399703653419136891

`∑[runs[A266188(2+n)]]`
-/

namespace A087815.P4399703653419136891
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266188 (2 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087815.P4399703653419136891

namespace A087815

/-- `∑[runs[A266188(2+n)]]` -/
def P4399703653419136891.Spec : Prop :=
  ∀ n, (P4399703653419136891.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P7243491593660205784

`lt[1, Δ[A087686(n+1)]]`
-/

namespace A087815.P7243491593660205784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A087815.P7243491593660205784

namespace A087815

/-- `lt[1, Δ[A087686(n+1)]]` -/
def P7243491593660205784.Spec : Prop :=
  ∀ n, (P7243491593660205784.a n : ℤ) = A087815 (n + 1)

end A087815

/-! ## A087815.P1455778076601025135

`lt[1, runs[A080677(n+1)]]`
-/

namespace A087815.P1455778076601025135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080677 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A087815.P1455778076601025135

namespace A087815

/-- `lt[1, runs[A080677(n+1)]]` -/
def P1455778076601025135.Spec : Prop :=
  ∀ n, (P1455778076601025135.a n : ℤ) = A087815 (n + 1)

end A087815

/-!
# A087816: a(n) = a(a(n-1)) + a(n - 1 - a(n-1)) with a(1) = a(2) = 1.

The programs for A087816, the canonical program `A087816.P1284724406659710023` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087816 has offset 1).

The definition of A087816 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(n-1)-1)+a(n-1-a(n-1))` (program `A087816.P1284724406659710023`, by `A087816.P1284724406659710023.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087816.P1284724406659710023

`a(a(n-1)-1)+a(n-1-a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087816

/-- `a(a(n-1)-1)+a(n-1-a(n-1))` -/
def P1284724406659710023.Spec : Prop :=
  ∀ n, (P1284724406659710023.a n : ℤ) = A087816 (n + 1)

theorem P1284724406659710023.correct : P1284724406659710023.Spec := by
  intro n
  simp only [A087816, Nat.add_sub_cancel]

end A087816

/-! ## A087816.P18112214849068138881

`A080677(n+2)-1`
-/

namespace A087816.P18112214849068138881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080677 (n + 2) - 1

end

end A087816.P18112214849068138881

namespace A087816

/-- `A080677(n+2)-1` -/
def P18112214849068138881.Spec : Prop :=
  ∀ n, P18112214849068138881.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P16718551559038472003

`n+2-A004001(n+2)`
-/

namespace A087816.P16718551559038472003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A004001 (n + 2)

end

end A087816.P16718551559038472003

namespace A087816

/-- `n+2-A004001(n+2)` -/
def P16718551559038472003.Spec : Prop :=
  ∀ n, P16718551559038472003.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P8627015739177522306

`a(a(n-1)-1)+a(n-(a(n-1)+1))` with `a(0)=1, a(1)=1`
-/

namespace A087816.P8627015739177522306
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (a (n - 1) - 1) + a (n - (a (n - 1) + 1))

end

end A087816.P8627015739177522306

namespace A087816

/-- `a(a(n-1)-1)+a(n-(a(n-1)+1))` -/
def P8627015739177522306.Spec : Prop :=
  ∀ n, (P8627015739177522306.a n : ℤ) = A087816 (n + 1)

/-- Found by the tactic `unfold_grind`. -/
theorem P8627015739177522306.correct : P8627015739177522306.Spec := by
  sequence_tactic Tactics.unfold_grind [A087816] [A087816.P8627015739177522306.a, A087816.P1284724406659710023.a] []

end A087816

/-! ## A087816.P9933965909090328202

`∑[1-A093879(n+1)]`
-/

namespace A087816.P9933965909090328202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A093879 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P9933965909090328202

namespace A087816

/-- `∑[1-A093879(n+1)]` -/
def P9933965909090328202.Spec : Prop :=
  ∀ n, P9933965909090328202.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P324040862357146867

`∑[char[A087686(n+1)-2]]`
-/

namespace A087816.P324040862357146867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087686 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P324040862357146867

namespace A087816

/-- `∑[char[A087686(n+1)-2]]` -/
def P324040862357146867.Spec : Prop :=
  ∀ n, (P324040862357146867.a n : ℤ) = A087816 (n + 1)

end A087816

/-! ## A087816.P18137087190793109257

`(n-A004074(n+2))/2+1`
-/

namespace A087816.P18137087190793109257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A004074 (n + 2) : ℚ) / 2 + 1

end

end A087816.P18137087190793109257

namespace A087816

/-- `(n-A004074(n+2))/2+1` -/
def P18137087190793109257.Spec : Prop :=
  ∀ n, P18137087190793109257.a n = (A087816 (n + 1) : ℚ)

end A087816

/-! ## A087816.P13164177997212418040

`A008619(n-A004074(n+2))`
-/

namespace A087816.P13164177997212418040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ((n : ℤ) - A004074 (n + 2)).toNat

end

end A087816.P13164177997212418040

namespace A087816

/-- `A008619(n-A004074(n+2))` -/
def P13164177997212418040.Spec : Prop :=
  ∀ n, P13164177997212418040.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P16285554526445775263

`A028242(n-A004074(n+2))`
-/

namespace A087816.P16285554526445775263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 ((n : ℤ) - A004074 (n + 2)).toNat

end

end A087816.P16285554526445775263

namespace A087816

/-- `A028242(n-A004074(n+2))` -/
def P16285554526445775263.Spec : Prop :=
  ∀ n, P16285554526445775263.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P7570458688398782468

`A080513(n-A004074(n+2))`
-/

namespace A087816.P7570458688398782468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 ((n : ℤ) - A004074 (n + 2)).toNat

end

end A087816.P7570458688398782468

namespace A087816

/-- `A080513(n-A004074(n+2))` -/
def P7570458688398782468.Spec : Prop :=
  ∀ n, P7570458688398782468.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P9425589182871370222

`A266349(n+1)+A053645(n+1)`
-/

namespace A087816.P9425589182871370222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266349 (n + 1) + A053645 (n + 1)

end

end A087816.P9425589182871370222

namespace A087816

/-- `A266349(n+1)+A053645(n+1)` -/
def P9425589182871370222.Spec : Prop :=
  ∀ n, P9425589182871370222.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P3062807836737304796

`∑[A276441(n+2)%2]`
-/

namespace A087816.P3062807836737304796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276441 (n + 2)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P3062807836737304796

namespace A087816

/-- `∑[A276441(n+2)%2]` -/
def P3062807836737304796.Spec : Prop :=
  ∀ n, P3062807836737304796.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P14178136218204768828

`∑[abs(Δ[A080677(n+1)])]`
-/

namespace A087816.P14178136218204768828
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080677 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P14178136218204768828

namespace A087816

/-- `∑[abs(Δ[A080677(n+1)])]` -/
def P14178136218204768828.Spec : Prop :=
  ∀ n, P14178136218204768828.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P4043116999587599870

`∑[floor(atan(A051135(n+2)))]`
-/

namespace A087816.P4043116999587599870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (A051135 (n + 2) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P4043116999587599870

namespace A087816

/-- `∑[floor(atan(A051135(n+2)))]` -/
def P4043116999587599870.Spec : Prop :=
  ∀ n, P4043116999587599870.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P13955521771555371278

`∑[A157928(A265332(n+2))]`
-/

namespace A087816.P13955521771555371278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 (A265332 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P13955521771555371278

namespace A087816

/-- `∑[A157928(A265332(n+2))]` -/
def P13955521771555371278.Spec : Prop :=
  ∀ n, P13955521771555371278.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P2650796552776455295

`∑[A000045(Δ[A080677(n+1)])]`
-/

namespace A087816.P2650796552776455295
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080677 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P2650796552776455295

namespace A087816

/-- `∑[A000045(Δ[A080677(n+1)])]` -/
def P2650796552776455295.Spec : Prop :=
  ∀ n, P2650796552776455295.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P2377627232072608712

`A267110(A088359(n+2)-(n+2))`
-/

namespace A087816.P2377627232072608712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267110 (A088359 (n + 2) - (n + 2 : ℤ)).toNat

end

end A087816.P2377627232072608712

namespace A087816

/-- `A267110(A088359(n+2)-(n+2))` -/
def P2377627232072608712.Spec : Prop :=
  ∀ n, P2377627232072608712.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P996945731672666458

`n+1-A209861(A266341(A209862(n+1)))`
-/

namespace A087816.P996945731672666458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A209861 (A266341 (A209862 (n + 1)).toNat).toNat

end

end A087816.P996945731672666458

namespace A087816

/-- `n+1-A209861(A266341(A209862(n+1)))` -/
def P996945731672666458.Spec : Prop :=
  ∀ n, P996945731672666458.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P12396341761112925229

`∑[A000035(A267111(n+2)+1)]`
-/

namespace A087816.P12396341761112925229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A267111 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087816.P12396341761112925229

namespace A087816

/-- `∑[A000035(A267111(n+2)+1)]` -/
def P12396341761112925229.Spec : Prop :=
  ∀ n, P12396341761112925229.a n = A087816 (n + 1)

end A087816

/-! ## A087816.P2488548771932112935

`A062050(A266349(n+1)+n)`
-/

namespace A087816.P2488548771932112935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062050 (A266349 (n + 1) + (n : ℤ)).toNat

end

end A087816.P2488548771932112935

namespace A087816

/-- `A062050(A266349(n+1)+n)` -/
def P2488548771932112935.Spec : Prop :=
  ∀ n, P2488548771932112935.a n = A087816 (n + 1)

end A087816

/-!
# A087817: a(n) = a(a(a(n-1)))+a(n-a(n-1)) with a(1)=a(2)=1.

The programs for A087817, the canonical program `A087817.P3851716133332842273` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087817 has offset 1).

The definition of A087817 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(n-1)-1)-1)+a(n-a(n-1))` (program `A087817.P3851716133332842273`, by `A087817.P3851716133332842273.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087817.P3851716133332842273

`a(a(a(n-1)-1)-1)+a(n-a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087817

/-- `a(a(a(n-1)-1)-1)+a(n-a(n-1))` -/
def P3851716133332842273.Spec : Prop :=
  ∀ n, (P3851716133332842273.a n : ℤ) = A087817 (n + 1)

theorem P3851716133332842273.correct : P3851716133332842273.Spec := by
  intro n
  simp only [A087817, Nat.add_sub_cancel]

end A087817

/-!
# A087823: a(1) = a(2) = 1; for n > 2, a(n) = a(a(a(n-2))) + a(n-a(n-2)).

The programs for A087823, the canonical program `A087823.P1046021616774446307` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087823 has offset 1).

The definition of A087823 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(n-2)-1)-1)+a(n-a(n-2))` (program `A087823.P1046021616774446307`, by `A087823.P1046021616774446307.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087823.P1046021616774446307

`a(a(a(n-2)-1)-1)+a(n-a(n-2))` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087823

/-- `a(a(a(n-2)-1)-1)+a(n-a(n-2))` -/
def P1046021616774446307.Spec : Prop :=
  ∀ n, (P1046021616774446307.a n : ℤ) = A087823 (n + 1)

theorem P1046021616774446307.correct : P1046021616774446307.Spec := by
  intro n
  simp only [A087823, Nat.add_sub_cancel]

end A087823

/-! ## A087823.P15694515636728956401

`A000523(A218572(n)+A084937(n+1))`
-/

namespace A087823.P15694515636728956401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A218572 (n + 11) + A084937 (n + 1)).toNat

end

end A087823.P15694515636728956401

namespace A087823

/-- `A000523(A218572(n)+A084937(n+1))` -/
def P15694515636728956401.Spec : Prop :=
  ∀ n, P15694515636728956401.a n = A087823 (n + 1)

end A087823

/-! ## A087823.P16134077683484523477

`A130822(∑[A290103(A281965(n))])`
-/

namespace A087823.P16134077683484523477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (A281965 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130822 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A087823.P16134077683484523477

namespace A087823

/-- `A130822(∑[A290103(A281965(n))])` -/
def P16134077683484523477.Spec : Prop :=
  ∀ n, P16134077683484523477.a n = A087823 (n + 1)

end A087823

/-! ## A087823.P14820405158756378857

`A000196(A003056(A022554(n+2)²))`
-/

namespace A087823.P14820405158756378857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A003056 (A022554 (n + 2) ^ 2).toNat).toNat

end

end A087823.P14820405158756378857

namespace A087823

/-- `A000196(A003056(A022554(n+2)²))` -/
def P14820405158756378857.Spec : Prop :=
  ∀ n, P14820405158756378857.a n = A087823 (n + 1)

end A087823

/-! ## A087823.P11635255156712365590

`A325678(A359503(n+1))`
-/

namespace A087823.P11635255156712365590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325678 (A359503 (n + 1)).toNat

end

end A087823.P11635255156712365590

namespace A087823

/-- `A325678(A359503(n+1))` -/
def P11635255156712365590.Spec : Prop :=
  ∀ n, P11635255156712365590.a n = A087823 (n + 1)

end A087823

/-!
# A087824: a(n) = number of times n occurs in A087817.

The programs for A087824, the canonical program `A087824.P13429769995094735422` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087824 has offset 1).

The definition of A087824 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 510 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087824.P13429769995094735422

`runs[A087817(n+1)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087824

/-- `runs[A087817(n+1)]` -/
def P13429769995094735422.Spec : Prop :=
  ∀ n, (P13429769995094735422.a n : ℤ) = A087824 (n + 1)

theorem P13429769995094735422.correct : P13429769995094735422.Spec := by
  intro n
  simp only [A087824, Nat.add_sub_cancel]

end A087824

/-! ## A087824.P2172561821010386463

`A023133(A072189(n)+1+n)`
-/

namespace A087824.P2172561821010386463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023133 (A072189 n + 1 + (n : ℤ)).toNat

end

end A087824.P2172561821010386463

namespace A087824

/-- `A023133(A072189(n)+1+n)` -/
def P2172561821010386463.Spec : Prop :=
  ∀ n, P2172561821010386463.a n = A087824 (n + 1)

end A087824

/-! ## A087824.P16466861826844149452

`A023133(n+1)+A000122((3*n+1)*10*n)`
-/

namespace A087824.P16466861826844149452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023133 (n + 1) + A000122 ((3 * n + 1) * (10 * n))

end

end A087824.P16466861826844149452

namespace A087824

/-- `A023133(n+1)+A000122((3*n+1)*10*n)` -/
def P16466861826844149452.Spec : Prop :=
  ∀ n, P16466861826844149452.a n = A087824 (n + 1)

end A087824

/-! ## A087824.P5903182832737178245

`A023133(n+1)+A000007(A023109(n))`
-/

namespace A087824.P5903182832737178245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023133 (n + 1) + A000007 (A023109 n).toNat

end

end A087824.P5903182832737178245

namespace A087824

/-- `A023133(n+1)+A000007(A023109(n))` -/
def P5903182832737178245.Spec : Prop :=
  ∀ n, P5903182832737178245.a n = A087824 (n + 1)

end A087824

/-! ## A087824.P4116938772328812412

`A101455(A087997(n+1))+A023133(n+1)`
-/

namespace A087824.P4116938772328812412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 (A087997 (n + 1)).toNat + A023133 (n + 1)

end

end A087824.P4116938772328812412

namespace A087824

/-- `A101455(A087997(n+1))+A023133(n+1)` -/
def P4116938772328812412.Spec : Prop :=
  ∀ n, P4116938772328812412.a n = A087824 (n + 1)

end A087824

/-!
# A087825: a(n) = number of times n occurs in A087823.

The programs for A087825, the canonical program `A087825.P8692940898795151486` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087825 has offset 1).

The definition of A087825 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2793 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087825.P8692940898795151486

`runs[a(n-a(n-2))+a(a(a(n-2)-1)-1)]` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087825

/-- `runs[a(n-a(n-2))+a(a(a(n-2)-1)-1)]` -/
def P8692940898795151486.Spec : Prop :=
  ∀ n, (P8692940898795151486.a n : ℤ) = A087825 (n + 1)

theorem P8692940898795151486.correct : P8692940898795151486.Spec := by
  intro n
  simp only [A087825, Nat.add_sub_cancel]

end A087825

/-! ## A087825.P12529332288842301452

`runs[A087823(1+n)]`
-/

namespace A087825.P12529332288842301452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087823 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A087825.P12529332288842301452

namespace A087825

/-- `runs[A087823(1+n)]` -/
def P12529332288842301452.Spec : Prop :=
  ∀ n, (P12529332288842301452.a n : ℤ) = A087825 (n + 1)

end A087825

/-! ## A087825.P9564079637962374864

`runs[A087823(A028310(n))]-A000007(n)`
-/

namespace A087825.P9564079637962374864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087823 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - A000007 n

end

end A087825.P9564079637962374864

namespace A087825

/-- `runs[A087823(A028310(n))]-A000007(n)` -/
def P9564079637962374864.Spec : Prop :=
  ∀ n, P9564079637962374864.a n = A087825 (n + 1)

end A087825

/-! ## A087825.P12158579218243983618

`A000700(n+1)+A000002(A298119(2*(n+2)))`
-/

namespace A087825.P12158579218243983618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (n + 1) + A000002 (A298119 (2 * (n + 2))).toNat

end

end A087825.P12158579218243983618

namespace A087825

/-- `A000700(n+1)+A000002(A298119(2*(n+2)))` -/
def P12158579218243983618.Spec : Prop :=
  ∀ n, P12158579218243983618.a n = A087825 (n + 1)

end A087825

/-! ## A087825.P11253006433226952168

`A101080(A006127(n+1)+A000040(2*n+3))`
-/

namespace A087825.P11253006433226952168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101080 (A006127 (n + 1) + A000040 (2 * n + 3)).toNat

end

end A087825.P11253006433226952168

namespace A087825

/-- `A101080(A006127(n+1)+A000040(2*n+3))` -/
def P11253006433226952168.Spec : Prop :=
  ∀ n, P11253006433226952168.a n = A087825 (n + 1)

end A087825

/-!
# A087826: a(n) = a(n-a(n-1)) + a(a(n-a(n-2))).

The programs for A087826, the canonical program `A087826.P2960150435277069079` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087826 has offset 1).

The definition of A087826 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(a(n-a(n-2))-1)` (program `A087826.P2960150435277069079`, by `A087826.P2960150435277069079.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087826.P2960150435277069079

`a(n-a(n-1))+a(a(n-a(n-2))-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087826

/-- `a(n-a(n-1))+a(a(n-a(n-2))-1)` -/
def P2960150435277069079.Spec : Prop :=
  ∀ n, (P2960150435277069079.a n : ℤ) = A087826 (n + 1)

theorem P2960150435277069079.correct : P2960150435277069079.Spec := by
  intro n
  simp only [A087826, Nat.add_sub_cancel]

end A087826

/-!
# A087827: a(n) = a(a(Min(n-1,Abs(n-a(n-1)))))+a(Abs(n-a(n-3))).

The programs for A087827, the canonical program `A087827.P15504584257190939434` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087827 has offset 0).

The definition of A087827 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087827.P15504584257190939434

`a(a(min(n, abs(n+1-a(n-1)))-1)-1)+a(abs(n+1-a(n-3))-1)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087827

/-- `a(a(min(n, abs(n+1-a(n-1)))-1)-1)+a(abs(n+1-a(n-3))-1)` -/
def P15504584257190939434.Spec : Prop :=
  ∀ n, (P15504584257190939434.a n : ℤ) = A087827 n

theorem P15504584257190939434.correct : P15504584257190939434.Spec := by
  intro n
  simp only [A087827]

end A087827

/-!
# A087829: a(n) = a(a(abs(n - a(n-1)))) + a(abs(n - a(n-4))).

The programs for A087829, the canonical program `A087829.P9592450090829534745` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087829 has offset 1).

The definition of A087829 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(abs(n+1-a(n-1))-1)-1)+a(abs(n+1-a(n-4))-1)` (program `A087829.P9592450090829534745`, by `A087829.P9592450090829534745.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087829.P9592450090829534745

`a(a(abs(n+1-a(n-1))-1)-1)+a(abs(n+1-a(n-4))-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087829

/-- `a(a(abs(n+1-a(n-1))-1)-1)+a(abs(n+1-a(n-4))-1)` -/
def P9592450090829534745.Spec : Prop :=
  ∀ n, (P9592450090829534745.a n : ℤ) = A087829 (n + 1)

theorem P9592450090829534745.correct : P9592450090829534745.Spec := by
  intro n
  simp only [A087829, Nat.add_sub_cancel]

end A087829

/-!
# A087831: a(n) = a(abs(n-a(n-1))) + a(a(abs(n-a(n-4)))) if n>4, a(n) = 1 otherwise.

The programs for A087831, the canonical program `A087831.P3426740610933966246` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087831 has offset 0).

The definition of A087831 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(abs(n-a(n-1)))+a(a(abs(n-a(n-4))))` (program `A087831.P3426740610933966246`, by `A087831.P3426740610933966246.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087831.P3426740610933966246

`a(abs(n-a(n-1)))+a(a(abs(n-a(n-4))))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087831

/-- `a(abs(n-a(n-1)))+a(a(abs(n-a(n-4))))` -/
def P3426740610933966246.Spec : Prop :=
  ∀ n, (P3426740610933966246.a n : ℤ) = A087831 n

theorem P3426740610933966246.correct : P3426740610933966246.Spec := by
  intro n
  simp only [A087831]

end A087831

/-! ## A087831.P16928695210920774257

`a(n-a(n-1))+a(a(n-a(n-4)))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A087831.P16928695210920774257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  a (n - a (n - 1)) + a (a (n - a (n - 4)))

end

end A087831.P16928695210920774257

namespace A087831

/-- `a(n-a(n-1))+a(a(n-a(n-4)))` -/
def P16928695210920774257.Spec : Prop :=
  ∀ n, (P16928695210920774257.a n : ℤ) = A087831 n

end A087831

/-!
# A087834: a(n) = a(a(a(n-1))) + a(n - 1 - a(n-2)).

The programs for A087834, the canonical program `A087834.P15187976308966543059` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087834 has offset 1).

The definition of A087834 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(n-1)-1)-1)+a(n-1-a(n-2))` (program `A087834.P15187976308966543059`, by `A087834.P15187976308966543059.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087834.P15187976308966543059

`a(a(a(n-1)-1)-1)+a(n-1-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087834

/-- `a(a(a(n-1)-1)-1)+a(n-1-a(n-2))` -/
def P15187976308966543059.Spec : Prop :=
  ∀ n, (P15187976308966543059.a n : ℤ) = A087834 (n + 1)

theorem P15187976308966543059.correct : P15187976308966543059.Spec := by
  intro n
  simp only [A087834, Nat.add_sub_cancel]

end A087834

/-! ## A087834.P11769888094833156883

`∑[A298934(p?[A131967(n+3)])]`
-/

namespace A087834.P11769888094833156883
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131967 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298934 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087834.P11769888094833156883

namespace A087834

/-- `∑[A298934(p?[A131967(n+3)])]` -/
def P11769888094833156883.Spec : Prop :=
  ∀ n, P11769888094833156883.a n = A087834 (n + 1)

end A087834

/-! ## A087834.P5736956512318328262

`A055980(A177263(n+1)+A085195(n))`
-/

namespace A087834.P5736956512318328262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055980 (A177263 (n + 1) + A085195 n).toNat

end

end A087834.P5736956512318328262

namespace A087834

/-- `A055980(A177263(n+1)+A085195(n))` -/
def P5736956512318328262.Spec : Prop :=
  ∀ n, P5736956512318328262.a n = A087834 (n + 1)

end A087834

/-! ## A087834.P15949749869070581204

`∑[A186719(A177853(A167289(n+1)))]`
-/

namespace A087834.P15949749869070581204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186719 (A177853 (A167289 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087834.P15949749869070581204

namespace A087834

/-- `∑[A186719(A177853(A167289(n+1)))]` -/
def P15949749869070581204.Spec : Prop :=
  ∀ n, P15949749869070581204.a n = A087834 (n + 1)

end A087834

/-! ## A087834.P17963306137089670522

`∑[A051731(n+1)*A054521(A246695(n))]`
-/

namespace A087834.P17963306137089670522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A054521 (A246695 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087834.P17963306137089670522

namespace A087834

/-- `∑[A051731(n+1)*A054521(A246695(n))]` -/
def P17963306137089670522.Spec : Prop :=
  ∀ n, P17963306137089670522.a n = A087834 (n + 1)

end A087834

/-!
# A087836: a(n) = a(a(a(a(n-1)))) + a(n - a(n-1)) with a(1)=a(2)=1.

The programs for A087836, the canonical program `A087836.P15487212198747360821` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087836 has offset 1).

The definition of A087836 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(a(n-1)-1)-1)-1)+a(n-a(n-1))` (program `A087836.P15487212198747360821`, by `A087836.P15487212198747360821.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087836.P15487212198747360821

`a(a(a(a(n-1)-1)-1)-1)+a(n-a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087836

/-- `a(a(a(a(n-1)-1)-1)-1)+a(n-a(n-1))` -/
def P15487212198747360821.Spec : Prop :=
  ∀ n, (P15487212198747360821.a n : ℤ) = A087836 (n + 1)

theorem P15487212198747360821.correct : P15487212198747360821.Spec := by
  intro n
  simp only [A087836, Nat.add_sub_cancel]

end A087836

/-! ## A087836.P13623776319081775030

`∑[A010054(A106179(2+n)+n)]`
-/

namespace A087836.P13623776319081775030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A106179 (2 + n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087836.P13623776319081775030

namespace A087836

/-- `∑[A010054(A106179(2+n)+n)]` -/
def P13623776319081775030.Spec : Prop :=
  ∀ n, P13623776319081775030.a n = A087836 (n + 1)

end A087836

/-! ## A087836.P18100860083454812010

`A107436(1+n)+A102681(A330195(n))`
-/

namespace A087836.P18100860083454812010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107436 (1 + n) + A102681 (A330195 n).toNat

end

end A087836.P18100860083454812010

namespace A087836

/-- `A107436(1+n)+A102681(A330195(n))` -/
def P18100860083454812010.Spec : Prop :=
  ∀ n, P18100860083454812010.a n = A087836 (n + 1)

end A087836

/-! ## A087836.P11866683010779790948

`gcd(∏[n+2]/2, round(sqrt(2*n)))`
-/

namespace A087836.P11866683010779790948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2)) (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)))

end

end A087836.P11866683010779790948

namespace A087836

/-- `gcd(∏[n+2]/2, round(sqrt(2*n)))` -/
def P11866683010779790948.Spec : Prop :=
  ∀ n, (P11866683010779790948.a n : ℤ) = A087836 (n + 1)

end A087836

/-! ## A087836.P9782401779673442008

`row(A352520(n))+1`
-/

namespace A087836.P9782401779673442008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A352520 n).toNat + 1

end

end A087836.P9782401779673442008

namespace A087836

/-- `row(A352520(n))+1` -/
def P9782401779673442008.Spec : Prop :=
  ∀ n, (P9782401779673442008.a n : ℤ) = A087836 (n + 1)

end A087836

/-! ## A087836.P8197264057481829886

`A002024(A352520(n)+1)`
-/

namespace A087836.P8197264057481829886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A352520 n + 1).toNat

end

end A087836.P8197264057481829886

namespace A087836

/-- `A002024(A352520(n)+1)` -/
def P8197264057481829886.Spec : Prop :=
  ∀ n, P8197264057481829886.a n = A087836 (n + 1)

end A087836

/-! ## A087836.P6216188370463250927

`round(sqrt(A096603(n+1)))`
-/

namespace A087836.P6216188370463250927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A096603 (n + 1) : ℝ))

end

end A087836.P6216188370463250927

namespace A087836

/-- `round(sqrt(A096603(n+1)))` -/
def P6216188370463250927.Spec : Prop :=
  ∀ n, P6216188370463250927.a n = A087836 (n + 1)

end A087836

/-! ## A087836.P2731319989014997808

`round(sqrt(A098177(n+1)))`
-/

namespace A087836.P2731319989014997808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A098177 (n + 1) : ℝ))

end

end A087836.P2731319989014997808

namespace A087836

/-- `round(sqrt(A098177(n+1)))` -/
def P2731319989014997808.Spec : Prop :=
  ∀ n, P2731319989014997808.a n = A087836 (n + 1)

end A087836

/-! ## A087836.P14550061601449987266

`round(sqrt(A131396(n+1)))`
-/

namespace A087836.P14550061601449987266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A131396 (n + 1) : ℝ))

end

end A087836.P14550061601449987266

namespace A087836

/-- `round(sqrt(A131396(n+1)))` -/
def P14550061601449987266.Spec : Prop :=
  ∀ n, P14550061601449987266.a n = A087836 (n + 1)

end A087836

/-! ## A087836.P11197871228776289460

`A271058(A102363(n))`
-/

namespace A087836.P11197871228776289460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271058 (A102363 n).toNat

end

end A087836.P11197871228776289460

namespace A087836

/-- `A271058(A102363(n))` -/
def P11197871228776289460.Spec : Prop :=
  ∀ n, P11197871228776289460.a n = A087836 (n + 1)

end A087836

/-!
# A087838: a[n] =a[a[a[a[n-2]]]]+ a[n - a[n-2]].

The programs for A087838, the canonical program `A087838.P2430822205584302269` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087838 has offset 1).

The definition of A087838 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(a(n-2)-1)-1)-1)+a(n-a(n-2))` (program `A087838.P2430822205584302269`, by `A087838.P2430822205584302269.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087838.P2430822205584302269

`a(a(a(a(n-2)-1)-1)-1)+a(n-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087838

/-- `a(a(a(a(n-2)-1)-1)-1)+a(n-a(n-2))` -/
def P2430822205584302269.Spec : Prop :=
  ∀ n, (P2430822205584302269.a n : ℤ) = A087838 (n + 1)

theorem P2430822205584302269.correct : P2430822205584302269.Spec := by
  intro n
  simp only [A087838, Nat.add_sub_cancel]

end A087838

/-! ## A087838.P16017760927376446277

`A000194(A008611(n)+record[A132426(n+1)])`
-/

namespace A087838.P16017760927376446277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A008611 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A087838.P16017760927376446277

namespace A087838

/-- `A000194(A008611(n)+record[A132426(n+1)])` -/
def P16017760927376446277.Spec : Prop :=
  ∀ n, P16017760927376446277.a n = A087838 (n + 1)

end A087838

/-! ## A087838.P13222662904309339160

`A081604(∑[A029837(3*n+1)*A109449(n)])`
-/

namespace A087838.P13222662904309339160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (3 * n + 1) * A109449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A087838.P13222662904309339160

namespace A087838

/-- `A081604(∑[A029837(3*n+1)*A109449(n)])` -/
def P13222662904309339160.Spec : Prop :=
  ∀ n, P13222662904309339160.a n = A087838 (n + 1)

end A087838

/-!
# A087839: a(n) = a(a(a(a(a(n-2))))) + a(n - a(n-2)).

The programs for A087839, the canonical program `A087839.P16165819626465236735` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087839 has offset 1).

The definition of A087839 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(a(a(n-2)-1)-1)-1)-1)+a(n-a(n-2))` (program `A087839.P16165819626465236735`, by `A087839.P16165819626465236735.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087839.P16165819626465236735

`a(a(a(a(a(n-2)-1)-1)-1)-1)+a(n-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087839

/-- `a(a(a(a(a(n-2)-1)-1)-1)-1)+a(n-a(n-2))` -/
def P16165819626465236735.Spec : Prop :=
  ∀ n, (P16165819626465236735.a n : ℤ) = A087839 (n + 1)

theorem P16165819626465236735.correct : P16165819626465236735.Spec := by
  intro n
  simp only [A087839, Nat.add_sub_cancel]

end A087839

/-! ## A087839.P241256096899222707

`row(n)+1-A079978(A106868(n+1))`
-/

namespace A087839.P241256096899222707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℤ) - A079978 (A106868 (n + 1)).toNat

end

end A087839.P241256096899222707

namespace A087839

/-- `row(n)+1-A079978(A106868(n+1))` -/
def P241256096899222707.Spec : Prop :=
  ∀ n, P241256096899222707.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P6831167784717967391

`A121934(n+1)%A003057(n+2)`
-/

namespace A087839.P6831167784717967391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A003057 (n + 2))

end

end A087839.P6831167784717967391

namespace A087839

/-- `A121934(n+1)%A003057(n+2)` -/
def P6831167784717967391.Spec : Prop :=
  ∀ n, P6831167784717967391.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P489583262630079965

`A106742(n+1)%A006960(n)`
-/

namespace A087839.P489583262630079965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106742 (n + 1)) (A006960 n)

end

end A087839.P489583262630079965

namespace A087839

/-- `A106742(n+1)%A006960(n)` -/
def P489583262630079965.Spec : Prop :=
  ∀ n, P489583262630079965.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P11728590705164719081

`and(A106742(n+1), A108898(n))`
-/

namespace A087839.P11728590705164719081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A106742 (n + 1)) (A108898 n)

end

end A087839.P11728590705164719081

namespace A087839

/-- `and(A106742(n+1), A108898(n))` -/
def P11728590705164719081.Spec : Prop :=
  ∀ n, P11728590705164719081.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P17985813539815831970

`comp[∑[n]]%(n+2)-A057428(A029138(n))`
-/

namespace A087839.P17985813539815831970
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % (n + 2) : ℕ) : ℤ) - A057428 (A029138 n).toNat

end

end A087839.P17985813539815831970

namespace A087839

/-- `comp[∑[n]]%(n+2)-A057428(A029138(n))` -/
def P17985813539815831970.Spec : Prop :=
  ∀ n, P17985813539815831970.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P4194691827435706948

`A106742(n+1)%A001550(n)`
-/

namespace A087839.P4194691827435706948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106742 (n + 1)) (A001550 n)

end

end A087839.P4194691827435706948

namespace A087839

/-- `A106742(n+1)%A001550(n)` -/
def P4194691827435706948.Spec : Prop :=
  ∀ n, P4194691827435706948.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P9343122571377129575

`and(A018886(n+1), A106742(n+1))`
-/

namespace A087839.P9343122571377129575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A018886 (n + 1)) (A106742 (n + 1))

end

end A087839.P9343122571377129575

namespace A087839

/-- `and(A018886(n+1), A106742(n+1))` -/
def P9343122571377129575.Spec : Prop :=
  ∀ n, P9343122571377129575.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P9942089226413869994

`and(A106742(n+1), A164291(n+2))`
-/

namespace A087839.P9942089226413869994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A106742 (n + 1)) (A164291 (n + 2))

end

end A087839.P9942089226413869994

namespace A087839

/-- `and(A106742(n+1), A164291(n+2))` -/
def P9942089226413869994.Spec : Prop :=
  ∀ n, P9942089226413869994.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P1791996849819655915

`and(A106742(n+1), A272263(n))`
-/

namespace A087839.P1791996849819655915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A106742 (n + 1)) (A272263 n)

end

end A087839.P1791996849819655915

namespace A087839

/-- `and(A106742(n+1), A272263(n))` -/
def P1791996849819655915.Spec : Prop :=
  ∀ n, P1791996849819655915.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P14035594746452043932

`and(A060160(n+1), A106742(n+1))`
-/

namespace A087839.P14035594746452043932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060160 (n + 1)) (A106742 (n + 1))

end

end A087839.P14035594746452043932

namespace A087839

/-- `and(A060160(n+1), A106742(n+1))` -/
def P14035594746452043932.Spec : Prop :=
  ∀ n, P14035594746452043932.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P8984536798638666259

`and(A106742(n+1), A176953(n))`
-/

namespace A087839.P8984536798638666259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A106742 (n + 1)) (A176953 n)

end

end A087839.P8984536798638666259

namespace A087839

/-- `and(A106742(n+1), A176953(n))` -/
def P8984536798638666259.Spec : Prop :=
  ∀ n, P8984536798638666259.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P12282842005848338240

`and(A106742(n+1), A135052(n))`
-/

namespace A087839.P12282842005848338240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A106742 (n + 1)) (A135052 n)

end

end A087839.P12282842005848338240

namespace A087839

/-- `and(A106742(n+1), A135052(n))` -/
def P12282842005848338240.Spec : Prop :=
  ∀ n, P12282842005848338240.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P3913112968426893646

`A267848(A005384(n+1))+A003056(n)`
-/

namespace A087839.P3913112968426893646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267848 (A005384 (n + 1)).toNat + A003056 n

end

end A087839.P3913112968426893646

namespace A087839

/-- `A267848(A005384(n+1))+A003056(n)` -/
def P3913112968426893646.Spec : Prop :=
  ∀ n, P3913112968426893646.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P6099298477492830936

`and(A035344(n), A106742(n+1))`
-/

namespace A087839.P6099298477492830936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035344 n) (A106742 (n + 1))

end

end A087839.P6099298477492830936

namespace A087839

/-- `and(A035344(n), A106742(n+1))` -/
def P6099298477492830936.Spec : Prop :=
  ∀ n, P6099298477492830936.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P10154209315382760227

`A130241(A084176(n+2))`
-/

namespace A087839.P10154209315382760227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130241 (A084176 (n + 2)).toNat

end

end A087839.P10154209315382760227

namespace A087839

/-- `A130241(A084176(n+2))` -/
def P10154209315382760227.Spec : Prop :=
  ∀ n, P10154209315382760227.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P10368626622307733168

`A106742(n+1)%A000980(n)`
-/

namespace A087839.P10368626622307733168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106742 (n + 1)) (A000980 n)

end

end A087839.P10368626622307733168

namespace A087839

/-- `A106742(n+1)%A000980(n)` -/
def P10368626622307733168.Spec : Prop :=
  ∀ n, P10368626622307733168.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P5301917794680362805

`A121373(A001748(3*n+4))+A002024(n+1)`
-/

namespace A087839.P5301917794680362805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A001748 (3 * n + 4)).toNat + A002024 (n + 1)

end

end A087839.P5301917794680362805

namespace A087839

/-- `A121373(A001748(3*n+4))+A002024(n+1)` -/
def P5301917794680362805.Spec : Prop :=
  ∀ n, P5301917794680362805.a n = A087839 (n + 1)

end A087839

/-! ## A087839.P6108566749327587102

`A399094(A133263(n))`
-/

namespace A087839.P6108566749327587102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399094 (A133263 n).toNat

end

end A087839.P6108566749327587102

namespace A087839

/-- `A399094(A133263(n))` -/
def P6108566749327587102.Spec : Prop :=
  ∀ n, P6108566749327587102.a n = A087839 (n + 1)

end A087839

/-!
# A087840: Sequence of primes P(i) such that j*P(i)# - P(i+1) and j*P(i)# + P(i+1) are consecutive primes with 0 < j < P(i+1).

The programs for A087840, there is no canonical definition to state claims against.
-/

/-! ## A087840.P10349359753636631456

`p?[A162189(3*n+2)-(A162202(3*(n+1))+1)]`
-/

namespace A087840.P10349359753636631456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162189 (3 * n + 2) - (A162202 (3 * (n + 1)) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087840.P10349359753636631456

/-!
# A087842: a(n) = a(a(a(n - a(n-1)))) + a(n - a(n-2)).

The programs for A087842, the canonical program `A087842.P1867981741169960807` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087842 has offset 1).

The definition of A087842 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(n-a(n-1))-1)-1)+a(n-a(n-2))` (program `A087842.P1867981741169960807`, by `A087842.P1867981741169960807.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087842.P1867981741169960807

`a(a(a(n-a(n-1))-1)-1)+a(n-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087842

/-- `a(a(a(n-a(n-1))-1)-1)+a(n-a(n-2))` -/
def P1867981741169960807.Spec : Prop :=
  ∀ n, (P1867981741169960807.a n : ℤ) = A087842 (n + 1)

theorem P1867981741169960807.correct : P1867981741169960807.Spec := by
  intro n
  simp only [A087842, Nat.add_sub_cancel]

end A087842

/-! ## A087842.P5953288977498140905

`A320656(A320681(n+7))+A000720(n+1)`
-/

namespace A087842.P5953288977498140905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320656 (A320681 (n + 7)).toNat + A000720 (n + 1)

end

end A087842.P5953288977498140905

namespace A087842

/-- `A320656(A320681(n+7))+A000720(n+1)` -/
def P5953288977498140905.Spec : Prop :=
  ∀ n, P5953288977498140905.a n = A087842 (n + 1)

end A087842

/-! ## A087842.P17415039698666932502

`A096268(A155118(A285275(n+1)))+A000720(n+1)`
-/

namespace A087842.P17415039698666932502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (A155118 (A285275 (n + 1)).toNat).toNat + A000720 (n + 1)

end

end A087842.P17415039698666932502

namespace A087842

/-- `A096268(A155118(A285275(n+1)))+A000720(n+1)` -/
def P17415039698666932502.Spec : Prop :=
  ∀ n, P17415039698666932502.a n = A087842 (n + 1)

end A087842

/-! ## A087842.P14091476655738262039

`A039966(A304792(n))+A000720(n+1)`
-/

namespace A087842.P14091476655738262039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039966 (A304792 n).toNat + A000720 (n + 1)

end

end A087842.P14091476655738262039

namespace A087842

/-- `A039966(A304792(n))+A000720(n+1)` -/
def P14091476655738262039.Spec : Prop :=
  ∀ n, P14091476655738262039.a n = A087842 (n + 1)

end A087842

/-!
# A087843: a(n) = a(n - a(n-1)) + a(a(a(n - a(n-2)))).

The programs for A087843, the canonical program `A087843.P897312371829918185` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087843 has offset 1).

The definition of A087843 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(a(a(n-a(n-2))-1)-1)` (program `A087843.P897312371829918185`, by `A087843.P897312371829918185.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087843.P897312371829918185

`a(n-a(n-1))+a(a(a(n-a(n-2))-1)-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087843

/-- `a(n-a(n-1))+a(a(a(n-a(n-2))-1)-1)` -/
def P897312371829918185.Spec : Prop :=
  ∀ n, (P897312371829918185.a n : ℤ) = A087843 (n + 1)

theorem P897312371829918185.correct : P897312371829918185.Spec := by
  intro n
  simp only [A087843, Nat.add_sub_cancel]

end A087843

/-!
# A087844: a(n) = a(a(a(min(n-1, abs(n - a(n-1)))))) + a(abs(n - a(n-3))).

The programs for A087844, the canonical program `A087844.P15003893444955261792` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087844 has offset 1).

The definition of A087844 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(min(n, abs(n+1-a(n-1)))-1)-1)-1)+a(abs(n+1-a(n-3))-1)` (program `A087844.P15003893444955261792`, by `A087844.P15003893444955261792.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087844.P15003893444955261792

`a(a(a(min(n, abs(n+1-a(n-1)))-1)-1)-1)+a(abs(n+1-a(n-3))-1)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087844

/-- `a(a(a(min(n, abs(n+1-a(n-1)))-1)-1)-1)+a(abs(n+1-a(n-3))-1)` -/
def P15003893444955261792.Spec : Prop :=
  ∀ n, (P15003893444955261792.a n : ℤ) = A087844 (n + 1)

theorem P15003893444955261792.correct : P15003893444955261792.Spec := by
  intro n
  simp only [A087844, Nat.add_sub_cancel]

end A087844

/-!
# A087845: a(n) = a(min(n-1,abs(n - a(n-1)))) + a(a(a(abs(n - a(n-3))))).

The programs for A087845, the canonical program `A087845.P163431297421828332` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087845 has offset 1).

The definition of A087845 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(min(n, abs(n+1-a(n-1)))-1)+a(a(a(abs(n+1-a(n-3))-1)-1)-1)` (program `A087845.P163431297421828332`, by `A087845.P163431297421828332.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087845.P163431297421828332

`a(min(n, abs(n+1-a(n-1)))-1)+a(a(a(abs(n+1-a(n-3))-1)-1)-1)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087845

/-- `a(min(n, abs(n+1-a(n-1)))-1)+a(a(a(abs(n+1-a(n-3))-1)-1)-1)` -/
def P163431297421828332.Spec : Prop :=
  ∀ n, (P163431297421828332.a n : ℤ) = A087845 (n + 1)

theorem P163431297421828332.correct : P163431297421828332.Spec := by
  intro n
  simp only [A087845, Nat.add_sub_cancel]

end A087845

/-! ## A087845.P4831403680448277363

`fp[log2(A197857(n+1))]`
-/

namespace A087845.P4831403680448277363
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A197857 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A087845.P4831403680448277363

namespace A087845

/-- `fp[log2(A197857(n+1))]` -/
def P4831403680448277363.Spec : Prop :=
  ∀ n, (P4831403680448277363.a n : ℤ) = A087845 (n + 1)

end A087845

/-! ## A087845.P4330040617944369426

`floor(log2(or(2, A086070(n+1))))`
-/

namespace A087845.P4330040617944369426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (Int.lor 2 (A086070 (n + 1))).toNat

end

end A087845.P4330040617944369426

namespace A087845

/-- `floor(log2(or(2, A086070(n+1))))` -/
def P4330040617944369426.Spec : Prop :=
  ∀ n, (P4330040617944369426.a n : ℤ) = A087845 (n + 1)

end A087845

/-! ## A087845.P9849402738464209115

`fp[log(A332660(2*n+1))]`
-/

namespace A087845.P9849402738464209115
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A332660 (2 * n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A087845.P9849402738464209115

namespace A087845

/-- `fp[log(A332660(2*n+1))]` -/
def P9849402738464209115.Spec : Prop :=
  ∀ n, (P9849402738464209115.a n : ℤ) = A087845 (n + 1)

end A087845

/-! ## A087845.P15527589252048353672

`lt[n, A332363(n+2)]-(n-1)`
-/

namespace A087845.P15527589252048353672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332363 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - ((n : ℤ) - 1)

end

end A087845.P15527589252048353672

namespace A087845

/-- `lt[n, A332363(n+2)]-(n-1)` -/
def P15527589252048353672.Spec : Prop :=
  ∀ n, P15527589252048353672.a n = A087845 (n + 1)

end A087845

/-!
# A087846: a(n) = a(a(a(abs(n - a(n-1))))) + a(abs(n - a(n-4))).

The programs for A087846, the canonical program `A087846.P8031265322413508769` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087846 has offset 1).

The definition of A087846 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(a(abs(n+1-a(n-1))-1)-1)-1)+a(abs(n+1-a(n-4))-1)` (program `A087846.P8031265322413508769`, by `A087846.P8031265322413508769.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087846.P8031265322413508769

`a(a(a(abs(n+1-a(n-1))-1)-1)-1)+a(abs(n+1-a(n-4))-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087846

/-- `a(a(a(abs(n+1-a(n-1))-1)-1)-1)+a(abs(n+1-a(n-4))-1)` -/
def P8031265322413508769.Spec : Prop :=
  ∀ n, (P8031265322413508769.a n : ℤ) = A087846 (n + 1)

theorem P8031265322413508769.correct : P8031265322413508769.Spec := by
  intro n
  simp only [A087846, Nat.add_sub_cancel]

end A087846

/-!
# A087847: a(n) = a(|n - a(n-1)|) + a(a(a(|n - a(n-4)|))).

The programs for A087847, the canonical program `A087847.P7525911667693672469` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087847 has offset 1).

The definition of A087847 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087847.P7525911667693672469

`a(abs(n+1-a(n-1))-1)+a(a(a(abs(n+1-a(n-4))-1)-1)-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087847

/-- `a(abs(n+1-a(n-1))-1)+a(a(a(abs(n+1-a(n-4))-1)-1)-1)` -/
def P7525911667693672469.Spec : Prop :=
  ∀ n, (P7525911667693672469.a n : ℤ) = A087847 (n + 1)

theorem P7525911667693672469.correct : P7525911667693672469.Spec := by
  intro n
  simp only [A087847, Nat.add_sub_cancel]

end A087847

/-! ## A087847.P17586066524249199489

`∑[char[3+A000217(A007318(n))]]+1`
-/

namespace A087847.P17586066524249199489
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 + A000217 (A007318 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087847.P17586066524249199489

namespace A087847

/-- `∑[char[3+A000217(A007318(n))]]+1` -/
def P17586066524249199489.Spec : Prop :=
  ∀ n, (P17586066524249199489.a n : ℤ) = A087847 (n + 1)

end A087847

/-! ## A087847.P8345990582797039612

`∑[char[A000124(A000120(n+1))+2]]+1`
-/

namespace A087847.P8345990582797039612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A000120 (n + 1)).toNat + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087847.P8345990582797039612

namespace A087847

/-- `∑[char[A000124(A000120(n+1))+2]]+1` -/
def P8345990582797039612.Spec : Prop :=
  ∀ n, (P8345990582797039612.a n : ℤ) = A087847 (n + 1)

end A087847

/-! ## A087847.P6855141589209640388

`∑[char[A000124(A386310(n+1))+2]]+1`
-/

namespace A087847.P6855141589209640388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A386310 (n + 1)).toNat + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087847.P6855141589209640388

namespace A087847

/-- `∑[char[A000124(A386310(n+1))+2]]+1` -/
def P6855141589209640388.Spec : Prop :=
  ∀ n, (P6855141589209640388.a n : ℤ) = A087847 (n + 1)

end A087847

/-! ## A087847.P4183302473766324408

`A001222(A247936(2*a(n-1)+n-1))` with `a(0)=1`
-/

namespace A087847.P4183302473766324408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001222 (A247936 (2 * a (n - 1) + ((n : ℤ) - 1)).toNat).toNat

end

end A087847.P4183302473766324408

namespace A087847

/-- `A001222(A247936(2*a(n-1)+n-1))` -/
def P4183302473766324408.Spec : Prop :=
  ∀ n, P4183302473766324408.a n = A087847 (n + 1)

end A087847

/-! ## A087847.P15437497581170803834

`∑[char[∑[A216416(7+(n-1)²)+n]]]`
-/

namespace A087847.P15437497581170803834
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216416 (7 + ((n : ℤ) - 1) ^ 2).toNat + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087847.P15437497581170803834

namespace A087847

/-- `∑[char[∑[A216416(7+(n-1)²)+n]]]` -/
def P15437497581170803834.Spec : Prop :=
  ∀ n, (P15437497581170803834.a n : ℤ) = A087847 (n + 1)

end A087847

/-! ## A087847.P11325795369708966488

`A070939(A113238(n+1)+1-n)`
-/

namespace A087847.P11325795369708966488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A113238 (n + 1) + 1 - (n : ℤ)).toNat

end

end A087847.P11325795369708966488

namespace A087847

/-- `A070939(A113238(n+1)+1-n)` -/
def P11325795369708966488.Spec : Prop :=
  ∀ n, P11325795369708966488.a n = A087847 (n + 1)

end A087847

/-! ## A087847.P17401171431630792996

`∑[char[A106470(n)*A180048(n)*(n+4)]]`
-/

namespace A087847.P17401171431630792996
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106470 n * A180048 n * (n + 4 : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087847.P17401171431630792996

namespace A087847

/-- `∑[char[A106470(n)*A180048(n)*(n+4)]]` -/
def P17401171431630792996.Spec : Prop :=
  ∀ n, (P17401171431630792996.a n : ℤ) = A087847 (n + 1)

end A087847

/-!
# A087849: a(n) = a(a(a(n-1))) + abs(2*a(n-1)-n) starting with 1,1.

The programs for A087849, there is no canonical definition to state claims against.
-/

/-! ## A087849.P6635422734427157955

`A185284(A035607(n))+A087850(n+1)`
-/

namespace A087849.P6635422734427157955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A035607 n).toNat + A087850 (n + 1)

end

end A087849.P6635422734427157955

/-! ## A087849.P9967455063310359905

`A185238(A096956(n))+A087850(n+1)`
-/

namespace A087849.P9967455063310359905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A096956 n).toNat + A087850 (n + 1)

end

end A087849.P9967455063310359905

/-! ## A087849.P2968799050717430704

`A107846(A181586(n))+A087850(n+1)`
-/

namespace A087849.P2968799050717430704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A181586 n).toNat + A087850 (n + 1)

end

end A087849.P2968799050717430704

/-! ## A087849.P10042184319422509385

`A185238(A123349(n))+A087850(n+1)`
-/

namespace A087849.P10042184319422509385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A123349 n).toNat + A087850 (n + 1)

end

end A087849.P10042184319422509385

/-! ## A087849.P2245313261541266140

`A185238(A187503(n))+A087850(n+1)`
-/

namespace A087849.P2245313261541266140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A187503 n).toNat + A087850 (n + 1)

end

end A087849.P2245313261541266140

/-!
# A087850: a(n) = a(a(a(a(a(n-1))))) + abs(2*a(n-1)-n).

The programs for A087850, there is no canonical definition to state claims against.
-/

/-! ## A087850.P10912723488509509166

`A087849(n+1)-A185238(A096956(n))`
-/

namespace A087850.P10912723488509509166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087849 (n + 1) - A185238 (A096956 n).toNat

end

end A087850.P10912723488509509166

/-! ## A087850.P7502167543771283483

`A087849(n+1)-A107846(A181586(n))`
-/

namespace A087850.P7502167543771283483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087849 (n + 1) - A107846 (A181586 n).toNat

end

end A087850.P7502167543771283483

/-! ## A087850.P11399992462986433244

`A087849(n+1)-A185238(A123349(n))`
-/

namespace A087850.P11399992462986433244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087849 (n + 1) - A185238 (A123349 n).toNat

end

end A087850.P11399992462986433244

/-! ## A087850.P9302143103519439842

`A087849(n+1)-A185238(A187503(n))`
-/

namespace A087850.P9302143103519439842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087849 (n + 1) - A185238 (A187503 n).toNat

end

end A087850.P9302143103519439842

/-!
# A087851: a(n) = abs(a(n-1) - floor(n*phi)), where phi=(1+sqrt(5))/2, with a(1) = a(2) = 1.

The programs for A087851, the canonical program `A087851.P7325155058653935309` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087851 has offset 1).

The definition of A087851 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `abs(a(n-1)-floor((n+1)*ϕ))` (program `A087851.P7325155058653935309`, by `A087851.P7325155058653935309.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087851.P266478362139337473

`floor((n+1)*ϕ)-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A087851.P266478362139337473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊(n + 1 : ℝ) * Real.goldenRatio⌋ - a (n - 1)

end

end A087851.P266478362139337473

namespace A087851

/-- `floor((n+1)*ϕ)-a(n-1)` -/
def P266478362139337473.Spec : Prop :=
  ∀ n, P266478362139337473.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P7325155058653935309

`abs(a(n-1)-floor((n+1)*ϕ))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087851

/-- `abs(a(n-1)-floor((n+1)*ϕ))` -/
def P7325155058653935309.Spec : Prop :=
  ∀ n, P7325155058653935309.a n = A087851 (n + 1)

theorem P7325155058653935309.correct : P7325155058653935309.Spec := by
  intro n
  simp only [A087851, Nat.add_sub_cancel]

end A087851

/-! ## A087851.P5242547999093009696

`floor(ϕ*(n+1)-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A087851.P5242547999093009696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊Real.goldenRatio * (n + 1 : ℝ) - (a (n - 1) : ℝ)⌋

end

end A087851.P5242547999093009696

namespace A087851

/-- `floor(ϕ*(n+1)-a(n-1))` -/
def P5242547999093009696.Spec : Prop :=
  ∀ n, P5242547999093009696.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P18287871230402187292

`-ceil(a(n-1)-ϕ*(n+1))` with `a(0)=1, a(1)=1`
-/

namespace A087851.P18287871230402187292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  -⌈(a (n - 1) : ℝ) - Real.goldenRatio * (n + 1 : ℝ)⌉

end

end A087851.P18287871230402187292

namespace A087851

/-- `-ceil(a(n-1)-ϕ*(n+1))` -/
def P18287871230402187292.Spec : Prop :=
  ∀ n, P18287871230402187292.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P15337992097234771841

`abs(comp[floor(n*ϕ²)]-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A087851.P15337992097234771841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  |(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - a (n - 1)|

end

end A087851.P15337992097234771841

namespace A087851

/-- `abs(comp[floor(n*ϕ²)]-a(n-1))` -/
def P15337992097234771841.Spec : Prop :=
  ∀ n, P15337992097234771841.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P5092220711318074811

`ceil(ϕ*(n+1))-a(n-1)-1` with `a(0)=1, a(1)=1`
-/

namespace A087851.P5092220711318074811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌈Real.goldenRatio * (n + 1 : ℝ)⌉ - a (n - 1) - 1

end

end A087851.P5092220711318074811

namespace A087851

/-- `ceil(ϕ*(n+1))-a(n-1)-1` -/
def P5092220711318074811.Spec : Prop :=
  ∀ n, P5092220711318074811.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P4771889118528841457

`Δ[a(n-2)+floor(n/(ϕ-1))]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A087851.P4771889118528841457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 2) + ⌊(n : ℝ) / (Real.goldenRatio - 1)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087851.P4771889118528841457

namespace A087851

/-- `Δ[a(n-2)+floor(n/(ϕ-1))]` -/
def P4771889118528841457.Spec : Prop :=
  ∀ n, P4771889118528841457.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P1286531590995797042

`a(n-2)+A001468(n)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A087851.P1286531590995797042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 2) + A001468 n

end

end A087851.P1286531590995797042

namespace A087851

/-- `a(n-2)+A001468(n)` -/
def P1286531590995797042.Spec : Prop :=
  ∀ n, P1286531590995797042.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P17912941392100293786

`abs(∑[A000201(n+1)*A105812(n)])`
-/

namespace A087851.P17912941392100293786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (n + 1) * A105812 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A087851.P17912941392100293786

namespace A087851

/-- `abs(∑[A000201(n+1)*A105812(n)])` -/
def P17912941392100293786.Spec : Prop :=
  ∀ n, P17912941392100293786.a n = A087851 (n + 1)

end A087851

/-! ## A087851.P16816414066669761400

`A129229(n+1)+A105812(n+1)`
-/

namespace A087851.P16816414066669761400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129229 (n + 1) + A105812 (n + 1)

end

end A087851.P16816414066669761400

namespace A087851

/-- `A129229(n+1)+A105812(n+1)` -/
def P16816414066669761400.Spec : Prop :=
  ∀ n, P16816414066669761400.a n = A087851 (n + 1)

end A087851

/-!
# A087854: Triangle read by rows: T(n,k) is the number of n-bead necklaces with exactly k different colored beads.

The programs for A087854, there is no canonical definition to state claims against.
-/

/-! ## A087854.P4451534584316191586

`A305541(1+n)+A273891(n+1)`
-/

namespace A087854.P4451534584316191586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305541 (1 + n) + A273891 (n + 1)

end

end A087854.P4451534584316191586

/-! ## A087854.P15237475288982312825

`A305541(n+1)+A214306(n+1)/A135278(n)`
-/

namespace A087854.P15237475288982312825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305541 (n + 1) : ℚ) + (A214306 (n + 1) : ℚ) / (A135278 n : ℚ)

end

end A087854.P15237475288982312825

/-! ## A087854.P10461907749104981801

`A305541(n+1)+A214306(n+1)/A074909(n+1)`
-/

namespace A087854.P10461907749104981801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305541 (n + 1) : ℚ) + (A214306 (n + 1) : ℚ) / (A074909 (n + 1) : ℚ)

end

end A087854.P10461907749104981801

/-! ## A087854.P1896061093209118908

`A305541(n+1)+A214306(n+1)/A007318(A014132(n+1))`
-/

namespace A087854.P1896061093209118908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305541 (n + 1) : ℚ) + (A214306 (n + 1) : ℚ) / (A007318 (A014132 (n + 1)).toNat : ℚ)

end

end A087854.P1896061093209118908

/-! ## A087854.P7005960630861954904

`A213935(n+1)/A135278(n)`
-/

namespace A087854.P7005960630861954904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213935 (n + 1) : ℚ) / (A135278 n : ℚ)

end

end A087854.P7005960630861954904

/-! ## A087854.P5384986370228041250

`A213935(n+1)/A074909(n+1)`
-/

namespace A087854.P5384986370228041250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213935 (n + 1) : ℚ) / (A074909 (n + 1) : ℚ)

end

end A087854.P5384986370228041250

/-! ## A087854.P633127913345067064

`A213935(n+1)/A007318(A014132(n+1))`
-/

namespace A087854.P633127913345067064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213935 (n + 1) : ℚ) / (A007318 (A014132 (n + 1)).toNat : ℚ)

end

end A087854.P633127913345067064

/-!
# A087855: a(n) = number of values k such that A086567(k) = n.

The programs for A087855, there is no canonical definition to state claims against.
-/

/-! ## A087855.P16249416092562547729

`A124737(A124750(n)+A033950(n+1))`
-/

namespace A087855.P16249416092562547729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124737 (A124750 n + A033950 (n + 1)).toNat

end

end A087855.P16249416092562547729

/-! ## A087855.P17178224437696049227

`A060130((n-1)^A000283(floor(sqrt(n))))`
-/

namespace A087855.P17178224437696049227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) ^ (A000283 (Nat.sqrt n) : ℤ))).toNat

end

end A087855.P17178224437696049227

/-! ## A087855.P17253475853682403342

`A001221(A109389(n)+A035047(n+1))`
-/

namespace A087855.P17253475853682403342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A109389 n + A035047 (n + 1)).toNat

end

end A087855.P17253475853682403342

/-! ## A087855.P16701575291926121160

`A124737(A109389(n)+A033950(n+1))`
-/

namespace A087855.P16701575291926121160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124737 (A109389 n + A033950 (n + 1)).toNat

end

end A087855.P16701575291926121160

/-! ## A087855.P497511990961398321

`A001221(abs(A323978(n)+A001333(n)))`
-/

namespace A087855.P497511990961398321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 |A323978 n + A001333 n|.toNat

end

end A087855.P497511990961398321

/-!
# A087856: Primes of the form 16*m^2 + 25, m=1,3,5,...

The programs for A087856, there is no canonical definition to state claims against.
-/

/-! ## A087856.P8024466482071724439

`∩[A087857(n+1), A142943(n+1)]`
-/

namespace A087856.P8024466482071724439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087857 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087856.P8024466482071724439

/-! ## A087856.P5240906241138478087

`∩[A142943(n+1), A346145(n+1)]`
-/

namespace A087856.P5240906241138478087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142943 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087856.P5240906241138478087

/-! ## A087856.P3909590856565137559

`∩[A087857(n+1), A142038(n+1)]`
-/

namespace A087856.P3909590856565137559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087857 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087856.P3909590856565137559

/-! ## A087856.P15954637720141913226

`∩[A087857(n+1), A325069(n+1)]`
-/

namespace A087856.P15954637720141913226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087857 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325069 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087856.P15954637720141913226

/-! ## A087856.P14430646133878043305

`∩[A142038(n+1), A346145(n+1)]`
-/

namespace A087856.P14430646133878043305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087856.P14430646133878043305

/-! ## A087856.P14554700429460910260

`∩[A325069(n+1), A346145(n+1)]`
-/

namespace A087856.P14554700429460910260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325069 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087856.P14554700429460910260

/-!
# A087857: Primes of the form 16*m^2 + 25 for m=1,2,3,...

The programs for A087857, there is no canonical definition to state claims against.
-/

/-! ## A087857.P15010443255526790901

`∩[A105126(n+1), A346145(n+1)]`
-/

namespace A087857.P15010443255526790901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P15010443255526790901

/-! ## A087857.P14813062146702728878

`∩[A107145(n+1), A346145(n+1)]`
-/

namespace A087857.P14813062146702728878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P14813062146702728878

/-! ## A087857.P10727340285244344224

`∩[A087877(n+1), A346145(n+1)]`
-/

namespace A087857.P10727340285244344224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087877 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P10727340285244344224

/-! ## A087857.P16405853125779524382

`p?[(4*n)²+25]`
-/

namespace A087857.P16405853125779524382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 * n) ^ 2 + 25

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A087857.P16405853125779524382

/-! ## A087857.P16786967028819365372

`∩[A332227(n+1), A346145(n+1)]`
-/

namespace A087857.P16786967028819365372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P16786967028819365372

/-! ## A087857.P4388751069131994742

`∩[A007519(n+1), A346145(n+1)]`
-/

namespace A087857.P4388751069131994742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P4388751069131994742

/-! ## A087857.P9053490342477996745

`∩[A033201(n+1), A346145(n+1)]`
-/

namespace A087857.P9053490342477996745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P9053490342477996745

/-! ## A087857.P4004336764050491193

`∩[A045390(n+1), A346145(n+1)]`
-/

namespace A087857.P4004336764050491193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P4004336764050491193

/-! ## A087857.P140758071768725775

`∩[A141180(n+1), A346145(n+1)]`
-/

namespace A087857.P140758071768725775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P140758071768725775

/-! ## A087857.P8695145261408894978

`∩[A155572(n+1), A346145(n+1)]`
-/

namespace A087857.P8695145261408894978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087857.P8695145261408894978

/-!
# A087858: Lesser of twin primes p such that 2^p-1 is prime.

The programs for A087858, there is no canonical definition to state claims against.
-/

/-! ## A087858.P11127533005767489619

`A077800(ceil(sqrt(7^n)))`
-/

namespace A087858.P11127533005767489619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077800 ⌈Real.sqrt (7 ^ n : ℝ)⌉.toNat

end

end A087858.P11127533005767489619

/-!
# A087860: Expansion of e.g.f.: (1-exp(x/(x-1)))/(1-x).

The programs for A087860, there is no canonical definition to state claims against.
-/

/-! ## A087860.P13293246939098046371

`n!-A009940(n)`
-/

namespace A087860.P13293246939098046371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A009940 n

end

end A087860.P13293246939098046371

/-! ## A087860.P14476377704168034871

`n!-A295381(∑[n+1]+n)`
-/

namespace A087860.P14476377704168034871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A295381 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A087860.P14476377704168034871

/-! ## A087860.P16615858013209112173

`A066668(n-1)+n*a(n-1)` with `a(0)=0`
-/

namespace A087860.P16615858013209112173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A066668 (n - 1) + (n : ℤ) * a (n - 1)

end

end A087860.P16615858013209112173

/-! ## A087860.P10965615164521672949

`A000142(n)-A009940(n)`
-/

namespace A087860.P10965615164521672949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A009940 n

end

end A087860.P10965615164521672949

/-! ## A087860.P4875238575302219807

`A028421(∑[n])-A009940(n)`
-/

namespace A087860.P4875238575302219807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028421 (∑ j ∈ Finset.range (n + 1), f1 j) - A009940 n

end

end A087860.P4875238575302219807

/-! ## A087860.P9411365769501747070

`A047920(∑[n])-A009940(n)`
-/

namespace A087860.P9411365769501747070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (∑ j ∈ Finset.range (n + 1), f1 j) - A009940 n

end

end A087860.P9411365769501747070

/-! ## A087860.P1897136138257043838

`Δ[A003422(n)]-A009940(n)`
-/

namespace A087860.P1897136138257043838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A009940 n

end

end A087860.P1897136138257043838

/-! ## A087860.P4351347198770809583

`A021009(∑[n])-A009940(n)`
-/

namespace A087860.P4351347198770809583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021009 (∑ j ∈ Finset.range (n + 1), f1 j) - A009940 n

end

end A087860.P4351347198770809583

/-! ## A087860.P16836225033397906381

`A000142(n)+A331326(n)-A331325(n)`
-/

namespace A087860.P16836225033397906381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n + (A331326 n - A331325 n)

end

end A087860.P16836225033397906381

/-!
# A087861: Primes of the form 16*m^2 + 81, m=1,2,3,...

The programs for A087861, there is no canonical definition to state claims against.
-/

/-! ## A087861.P2109221820049656183

`∩[A142398(n+1), A256775(n+1)]`
-/

namespace A087861.P2109221820049656183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142398 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087861.P2109221820049656183

/-! ## A087861.P14439495007395742934

`∩[A087877(n+1), A256775(n+1)]`
-/

namespace A087861.P14439495007395742934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087877 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087861.P14439495007395742934

/-! ## A087861.P15060142788109856634

`∩[A094407(n+1), A256775(n+1)]`
-/

namespace A087861.P15060142788109856634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087861.P15060142788109856634

/-! ## A087861.P255036439558531764

`∩[A107008(n+1), A256775(n+1)]`
-/

namespace A087861.P255036439558531764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107008 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087861.P255036439558531764

/-! ## A087861.P11484650848754314758

`p?[(4*n)²+81]`
-/

namespace A087861.P11484650848754314758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 * n) ^ 2 + 81

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A087861.P11484650848754314758

/-!
# A087862: Primes of the form 16*m^2 + 169, m=1,2,3,...

The programs for A087862, there is no canonical definition to state claims against.
-/

/-! ## A087862.P1975113942729412261

`p?[16*(n²+11)-7]`
-/

namespace A087862.P1975113942729412261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (16 * (n ^ 2 + 11) : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087862.P1975113942729412261

/-!
# A087863: a(n) = (n^3 + 24*n^2 + 65*n + 36)/6.

The programs for A087863, the canonical program `A087863.P10061681790655702229` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087863 has offset 0).

The definition of A087863 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^3+24*n²+65*n+36)/6` (program `A087863.P9255048535300697742`, by `A087863.P9255048535300697742.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087863.P7722320388924011219

`ogf((6-3x-3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A087863.P7722320388924011219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -3, -3, 1] [1, -4, 6, -4, 1] n

end

end A087863.P7722320388924011219

namespace A087863

/-- `ogf((6-3x-3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P7722320388924011219.Spec : Prop :=
  ∀ n, P7722320388924011219.a n = A087863 n

/-- Found by the tactic `generating_function`. -/
theorem P7722320388924011219.correct : P7722320388924011219.Spec := by
  sequence_tactic Tactics.generating_function [A087863] [A087863.P7722320388924011219.a, A087863.P10061681790655702229.a] [] {numerator := [6, -3, -3, 1], denominator := [1, -4, 6, -4, 1], expansion := "program", features := ["choose"]}

end A087863

/-! ## A087863.P9255048535300697742

`(n^3+24*n²+65*n+36)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A087863.P9255048535300697742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 3 + 24 * n ^ 2 + 65 * n + 36 : ℚ) / 6

end

end A087863.P9255048535300697742

namespace A087863

/-- `(n^3+24*n²+65*n+36)/6` -/
def P9255048535300697742.Spec : Prop :=
  ∀ n, P9255048535300697742.a n = (A087863 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9255048535300697742.correct : P9255048535300697742.Spec := by
  sequence_tactic Tactics.unfold_references [A087863] [A087863.P9255048535300697742.a, A087863.P10061681790655702229.a] [] {features := ["choose"]}

end A087863

/-! ## A087863.P6786017779200635746

`xor(-1, ∑[∑[-(n+7)]])`
-/

namespace A087863.P6786017779200635746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n + 7 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-1) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087863.P6786017779200635746

namespace A087863

/-- `xor(-1, ∑[∑[-(n+7)]])` -/
def P6786017779200635746.Spec : Prop :=
  ∀ n, P6786017779200635746.a n = A087863 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P6786017779200635746.correct : P6786017779200635746.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A087863] [A087863.P6786017779200635746.f2, A087863.P6786017779200635746.f1, A087863.P6786017779200635746.a, A087863.P10061681790655702229.a] []

end A087863

/-! ## A087863.P13647257461309386513

`∑[7+n]+a(n-1)` with `a(0)=6`
-/

namespace A087863.P13647257461309386513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 + n

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A087863.P13647257461309386513

namespace A087863

/-- `∑[7+n]+a(n-1)` -/
def P13647257461309386513.Spec : Prop :=
  ∀ n, (P13647257461309386513.a n : ℤ) = A087863 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13647257461309386513.correct : P13647257461309386513.Spec := by
  sequence_tactic Tactics.offset_window_closers [A087863] [A087863.P13647257461309386513.f1, A087863.P13647257461309386513.a, A087863.P10061681790655702229.a] []

end A087863

/-! ## A087863.P337897663061657737

`∑[∑[6-xor(n, -1)]]-1`
-/

namespace A087863.P337897663061657737
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - Int.xor (n : ℤ) (-1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A087863.P337897663061657737

namespace A087863

/-- `∑[∑[6-xor(n, -1)]]-1` -/
def P337897663061657737.Spec : Prop :=
  ∀ n, P337897663061657737.a n = A087863 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P337897663061657737.correct : P337897663061657737.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A087863] [A087863.P337897663061657737.f2, A087863.P337897663061657737.f1, A087863.P337897663061657737.a, A087863.P10061681790655702229.a] []

end A087863

/-! ## A087863.P10061681790655702229

`C(n+3, 3)+6*C(n+2, 2)-1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087863

/-- `C(n+3, 3)+6*C(n+2, 2)-1` -/
def P10061681790655702229.Spec : Prop :=
  ∀ n, P10061681790655702229.a n = A087863 n

theorem P10061681790655702229.correct : P10061681790655702229.Spec := by
  intro n
  simp only [A087863]

end A087863

/-! ## A087863.P16058857349712451913

`∑[A103517(n)+∑[n+5]]`
-/

namespace A087863.P16058857349712451913
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087863.P16058857349712451913

namespace A087863

/-- `∑[A103517(n)+∑[n+5]]` -/
def P16058857349712451913.Spec : Prop :=
  ∀ n, P16058857349712451913.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16058857349712451913.correct : P16058857349712451913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P16058857349712451913.f2, A087863.P16058857349712451913.f1, A087863.P16058857349712451913.a, A087863.P10061681790655702229.a] [A103517, A103517.P5904106709824261984.a]

end A087863

/-! ## A087863.P10308359231485740429

`∑[xor(∑[n+7], A000007(n))]`
-/

namespace A087863.P10308359231485740429
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) (A000007 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087863.P10308359231485740429

namespace A087863

/-- `∑[xor(∑[n+7], A000007(n))]` -/
def P10308359231485740429.Spec : Prop :=
  ∀ n, P10308359231485740429.a n = A087863 n

end A087863

/-! ## A087863.P103104094055356971

`∑[A253145(n)+6*(n+1)]`
-/

namespace A087863.P103104094055356971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n + (6 * (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087863.P103104094055356971

namespace A087863

/-- `∑[A253145(n)+6*(n+1)]` -/
def P103104094055356971.Spec : Prop :=
  ∀ n, P103104094055356971.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P103104094055356971.correct : P103104094055356971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P103104094055356971.f1, A087863.P103104094055356971.a, A087863.P10061681790655702229.a] [A253145, A253145.P11100362844238910885.a]

end A087863

/-! ## A087863.P5349604646980945310

`∑[A133263(n)+7*n+5]`
-/

namespace A087863.P5349604646980945310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n + (7 * n + 5 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087863.P5349604646980945310

namespace A087863

/-- `∑[A133263(n)+7*n+5]` -/
def P5349604646980945310.Spec : Prop :=
  ∀ n, P5349604646980945310.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5349604646980945310.correct : P5349604646980945310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P5349604646980945310.f1, A087863.P5349604646980945310.a, A087863.P10061681790655702229.a] [A133263, A133263.P2239587293626440969.a]

end A087863

/-! ## A087863.P14881405520216192331

`A096957(n)+A000096(n)`
-/

namespace A087863.P14881405520216192331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096957 n + A000096 n

end

end A087863.P14881405520216192331

namespace A087863

/-- `A096957(n)+A000096(n)` -/
def P14881405520216192331.Spec : Prop :=
  ∀ n, P14881405520216192331.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14881405520216192331.correct : P14881405520216192331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P14881405520216192331.a, A087863.P10061681790655702229.a] [A000096, A000096.P6925830517264718723.a, A096957, A096957.P6581323205033692975.a]

end A087863

/-! ## A087863.P16177061410770190632

`A096941(n)+A028387(n)`
-/

namespace A087863.P16177061410770190632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096941 n + A028387 n

end

end A087863.P16177061410770190632

namespace A087863

/-- `A096941(n)+A028387(n)` -/
def P16177061410770190632.Spec : Prop :=
  ∀ n, P16177061410770190632.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16177061410770190632.correct : P16177061410770190632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P16177061410770190632.a, A087863.P10061681790655702229.a] [A028387, A028387.P5954590561330899546.a, A096941, A096941.P2913443636160933883.a]

end A087863

/-! ## A087863.P10178004176701625688

`A101853(n+1)+A005563(n)`
-/

namespace A087863.P10178004176701625688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101853 (n + 1) + A005563 n

end

end A087863.P10178004176701625688

namespace A087863

/-- `A101853(n+1)+A005563(n)` -/
def P10178004176701625688.Spec : Prop :=
  ∀ n, P10178004176701625688.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10178004176701625688.correct : P10178004176701625688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P10178004176701625688.a, A087863.P10061681790655702229.a] [A005563, A005563.P13300161655551567421.a, A101853, A101853.P7519071076366296963.a]

end A087863

/-! ## A087863.P3553295100110637134

`A268581(n)+A134465(n+1)`
-/

namespace A087863.P3553295100110637134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268581 n + A134465 (n + 1)

end

end A087863.P3553295100110637134

namespace A087863

/-- `A268581(n)+A134465(n+1)` -/
def P3553295100110637134.Spec : Prop :=
  ∀ n, P3553295100110637134.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3553295100110637134.correct : P3553295100110637134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P3553295100110637134.a, A087863.P10061681790655702229.a] [A134465, A134465.P16491643903936341346.a, A268581, A268581.P13764220029622230360.a]

end A087863

/-! ## A087863.P12971311141921662193

`A302906(n)+A222001(n+1)`
-/

namespace A087863.P12971311141921662193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302906 n + A222001 (n + 1)

end

end A087863.P12971311141921662193

namespace A087863

/-- `A302906(n)+A222001(n+1)` -/
def P12971311141921662193.Spec : Prop :=
  ∀ n, P12971311141921662193.a n = A087863 n

end A087863

/-! ## A087863.P11064138307285193660

`A224141(n+1)-A158842(n)`
-/

namespace A087863.P11064138307285193660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224141 (n + 1) - A158842 n

end

end A087863.P11064138307285193660

namespace A087863

/-- `A224141(n+1)-A158842(n)` -/
def P11064138307285193660.Spec : Prop :=
  ∀ n, P11064138307285193660.a n = A087863 n

end A087863

/-! ## A087863.P5765250387757786670

`A051941(n+8)-A161680(n)`
-/

namespace A087863.P5765250387757786670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051941 (n + 8) - A161680 n

end

end A087863.P5765250387757786670

namespace A087863

/-- `A051941(n+8)-A161680(n)` -/
def P5765250387757786670.Spec : Prop :=
  ∀ n, P5765250387757786670.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5765250387757786670.correct : P5765250387757786670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P5765250387757786670.a, A087863.P10061681790655702229.a] [A051941, A051941.P11683458766758865164.a, A161680, A161680.P17206074215489759881.a]

end A087863

/-! ## A087863.P6153757458950918048

`∑[A340266(n+1)+A016873(n)]`
-/

namespace A087863.P6153757458950918048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340266 (n + 1) + A016873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087863.P6153757458950918048

namespace A087863

/-- `∑[A340266(n+1)+A016873(n)]` -/
def P6153757458950918048.Spec : Prop :=
  ∀ n, P6153757458950918048.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6153757458950918048.correct : P6153757458950918048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P6153757458950918048.f1, A087863.P6153757458950918048.a, A087863.P10061681790655702229.a] [A016873, A016873.P366335242068170250.a, A340266, A340266.P12078626713817964159.a]

end A087863

/-! ## A087863.P16595725893147159022

`A115067(n+1)+A023545(n+1)`
-/

namespace A087863.P16595725893147159022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115067 (n + 1) + A023545 (n + 1)

end

end A087863.P16595725893147159022

namespace A087863

/-- `A115067(n+1)+A023545(n+1)` -/
def P16595725893147159022.Spec : Prop :=
  ∀ n, P16595725893147159022.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16595725893147159022.correct : P16595725893147159022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P16595725893147159022.a, A087863.P10061681790655702229.a] [A023545, A023545.P13939464609245961382.a, A115067, A115067.P3639683867303312803.a]

end A087863

/-! ## A087863.P10562566884355908075

`A099776(n+1)+A006416(n+2)`
-/

namespace A087863.P10562566884355908075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099776 (n + 1) + A006416 (n + 2)

end

end A087863.P10562566884355908075

namespace A087863

/-- `A099776(n+1)+A006416(n+2)` -/
def P10562566884355908075.Spec : Prop :=
  ∀ n, P10562566884355908075.a n = A087863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10562566884355908075.correct : P10562566884355908075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087863] [A087863.P10562566884355908075.a, A087863.P10061681790655702229.a] [A006416, A006416.P3279485994420315076.a, A099776, A099776.P2051460282799887681.a]

end A087863

/-!
# A087864: Primes generated from A039726.

The programs for A087864, there is no canonical definition to state claims against.
-/

/-! ## A087864.P3344667633319401864

`∏[A039726(n+1)]+1`
-/

namespace A087864.P3344667633319401864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039726 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087864.P3344667633319401864

/-! ## A087864.P5732150846971448008

`∏[record[A083771(n+1)%A083781(3*n+4)]]+1`
-/

namespace A087864.P5732150846971448008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083771 (n + 1)) (A083781 (3 * n + 4))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087864.P5732150846971448008

/-! ## A087864.P13669211674249428177

`∏[A000040(A211544(n+3)%A323605(n+3))]+1`
-/

namespace A087864.P13669211674249428177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.tmod (A211544 (n + 3)) (A323605 (n + 3))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087864.P13669211674249428177

/-!
# A087865: Prime numbers of the form primepi(3^m), for some integer m.

The programs for A087865, there is no canonical definition to state claims against.
-/

/-! ## A087865.P13377950043993134732

`A055729(A251965(n+1))`
-/

namespace A087865.P13377950043993134732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055729 (A251965 (n + 1)).toNat

end

end A087865.P13377950043993134732

/-!
# A087866: Composition length of the n-th symmetric power of the natural representation of a finite subgroup of SL(2,C) of type E_8 (binary icosahedral group).

The programs for A087866, the canonical program `A087866.P558709570200697978` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087866 has offset 0).

The definition of A087866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087866.P558709570200697978

`∑[(-1)^n*A008651(n)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087866

/-- `∑[(-1)^n*A008651(n)]` -/
def P558709570200697978.Spec : Prop :=
  ∀ n, P558709570200697978.a n = A087866 n

theorem P558709570200697978.correct : P558709570200697978.Spec := by
  intro n
  simp only [A087866]

end A087866

/-! ## A087866.P12915456869943583160

`∑[A008651(n)*A033999(n)]`
-/

namespace A087866.P12915456869943583160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087866.P12915456869943583160

namespace A087866

/-- `∑[A008651(n)*A033999(n)]` -/
def P12915456869943583160.Spec : Prop :=
  ∀ n, P12915456869943583160.a n = A087866 n

/-- Found by the tactic `unfold_references`. -/
theorem P12915456869943583160.correct : P12915456869943583160.Spec := by
  sequence_tactic Tactics.unfold_references [A087866] [A087866.P12915456869943583160.f1, A087866.P12915456869943583160.a, A087866.P558709570200697978.f1, A087866.P558709570200697978.a] [A008651, A008651.P9233125498369644846.a, A033999, A033999.P17703899380244199787.a] {features := []}

end A087866

/-! ## A087866.P8894703559522409279

`∑[A008651(n)*A009001(2*n)]`
-/

namespace A087866.P8894703559522409279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 n * A009001 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087866.P8894703559522409279

namespace A087866

/-- `∑[A008651(n)*A009001(2*n)]` -/
def P8894703559522409279.Spec : Prop :=
  ∀ n, P8894703559522409279.a n = A087866 n

end A087866

/-! ## A087866.P12232717736086040611

`∑[A008651(n)*A056594(2*n)]`
-/

namespace A087866.P12232717736086040611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 n * A056594 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087866.P12232717736086040611

namespace A087866

/-- `∑[A008651(n)*A056594(2*n)]` -/
def P12232717736086040611.Spec : Prop :=
  ∀ n, P12232717736086040611.a n = A087866 n

end A087866

/-! ## A087866.P1475124280158051346

`∑[A008651(n)*A034947(2*n+1)]`
-/

namespace A087866.P1475124280158051346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 n * A034947 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087866.P1475124280158051346

namespace A087866

/-- `∑[A008651(n)*A034947(2*n+1)]` -/
def P1475124280158051346.Spec : Prop :=
  ∀ n, P1475124280158051346.a n = A087866 n

end A087866

/-! ## A087866.P15308342662531694653

`∑[A008651(n)/A056594(A005843(n))]`
-/

namespace A087866.P15308342662531694653
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008651 n : ℚ) / (A056594 (A005843 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087866.P15308342662531694653

namespace A087866

/-- `∑[A008651(n)/A056594(A005843(n))]` -/
def P15308342662531694653.Spec : Prop :=
  ∀ n, P15308342662531694653.a n = (A087866 n : ℚ)

end A087866

/-! ## A087866.P8798653627603146651

`A033182(A008591(n)-A059029(n))`
-/

namespace A087866.P8798653627603146651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (A008591 n - A059029 n).toNat

end

end A087866.P8798653627603146651

namespace A087866

/-- `A033182(A008591(n)-A059029(n))` -/
def P8798653627603146651.Spec : Prop :=
  ∀ n, P8798653627603146651.a n = A087866 n

end A087866

/-! ## A087866.P12500623085430191099

`A008651(A008591(n)-A059029(n))`
-/

namespace A087866.P12500623085430191099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A008591 n - A059029 n).toNat

end

end A087866.P12500623085430191099

namespace A087866

/-- `A008651(A008591(n)-A059029(n))` -/
def P12500623085430191099.Spec : Prop :=
  ∀ n, P12500623085430191099.a n = A087866 n

end A087866

/-!
# A087867: a(n) = A000959(n)^2 - 79*A000959(n) + 1601.

The programs for A087867, there is no canonical definition to state claims against.
-/

/-! ## A087867.P6357933318097260617

`A060566(A000959(n+1))`
-/

namespace A087867.P6357933318097260617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (A000959 (n + 1)).toNat

end

end A087867.P6357933318097260617

/-!
# A087870: Primes of the form (4n+1)^2 + (4m+2)^2 where n=1,2,3.., m=1,2,3..

The programs for A087870, there is no canonical definition to state claims against.
-/

/-! ## A087870.P10307265739357715764

`A007521(lt[A119714(2*n+5), A085046(n+3)])`
-/

namespace A087870.P10307265739357715764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119714 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085046 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007521 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A087870.P10307265739357715764

/-!
# A087871: Primes of the form (4*k + 1)^2 + (4*k + 2)^2 where k=0,1,2,3,...

The programs for A087871, the canonical program `A087871.P2035425261045132033` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087871 has offset 1).

The definition of A087871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087871.P186725081573409059

`record[A293958(4*n+1)]`
-/

namespace A087871.P186725081573409059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293958 (4 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087871.P186725081573409059

namespace A087871

/-- `record[A293958(4*n+1)]` -/
def P186725081573409059.Spec : Prop :=
  ∀ n, P186725081573409059.a n = A087871 (n + 1)

end A087871

/-! ## A087871.P4567706605286030867

`record[A125256(8*n+3)]`
-/

namespace A087871.P4567706605286030867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125256 (8 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087871.P4567706605286030867

namespace A087871

/-- `record[A125256(8*n+3)]` -/
def P4567706605286030867.Spec : Prop :=
  ∀ n, P4567706605286030867.a n = A087871 (n + 1)

end A087871

/-! ## A087871.P11934473825121653939

`record[or(1, A293958(A016813(n)))]`
-/

namespace A087871.P11934473825121653939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A293958 (A016813 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087871.P11934473825121653939

namespace A087871

/-- `record[or(1, A293958(A016813(n)))]` -/
def P11934473825121653939.Spec : Prop :=
  ∀ n, P11934473825121653939.a n = A087871 (n + 1)

end A087871

/-! ## A087871.P1945975671161689313

`record[A293958(A016813(n))%A055268(n+1)]`
-/

namespace A087871.P1945975671161689313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A293958 (A016813 n).toNat) (A055268 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087871.P1945975671161689313

namespace A087871

/-- `record[A293958(A016813(n))%A055268(n+1)]` -/
def P1945975671161689313.Spec : Prop :=
  ∀ n, P1945975671161689313.a n = A087871 (n + 1)

end A087871

/-! ## A087871.P2035425261045132033

`record[A014442(8*n+3)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A087871

/-- `record[A014442(8*n+3)]` -/
def P2035425261045132033.Spec : Prop :=
  ∀ n, P2035425261045132033.a n = A087871 (n + 1)

theorem P2035425261045132033.correct : P2035425261045132033.Spec := by
  intro n
  simp only [A087871, Nat.add_sub_cancel]

end A087871

/-! ## A087871.P5204026153161860860

`record[A259036(A168381(n+1)+1)]`
-/

namespace A087871.P5204026153161860860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (A168381 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087871.P5204026153161860860

namespace A087871

/-- `record[A259036(A168381(n+1)+1)]` -/
def P5204026153161860860.Spec : Prop :=
  ∀ n, P5204026153161860860.a n = A087871 (n + 1)

end A087871

/-! ## A087871.P15201375931507595836

`record[A259036(A004273(2*or(1, n)))]`
-/

namespace A087871.P15201375931507595836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (A004273 (2 * Nat.lor 1 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087871.P15201375931507595836

namespace A087871

/-- `record[A259036(A004273(2*or(1, n)))]` -/
def P15201375931507595836.Spec : Prop :=
  ∀ n, P15201375931507595836.a n = A087871 (n + 1)

end A087871

/-!
# A087872: Primes of the form (4*k + 3)^2 + (4*k + 2)^2 where k=0,1,2,3,...

The programs for A087872, the canonical program `A087872.P6196615648730476235` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087872 has offset 1).

The definition of A087872 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 787 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087872.P6196615648730476235

`∩[A102083(2*n+1), A027862(n+2)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A087872

/-- `∩[A102083(2*n+1), A027862(n+2)]` -/
def P6196615648730476235.Spec : Prop :=
  ∀ n, (P6196615648730476235.a n : ℤ) = A087872 (n + 1)

theorem P6196615648730476235.correct : P6196615648730476235.Spec := by
  intro n
  simp only [A087872, Nat.add_sub_cancel]

end A087872

/-! ## A087872.P1932356119397950216

`record[A293958(4*n+2)]`
-/

namespace A087872.P1932356119397950216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293958 (4 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087872.P1932356119397950216

namespace A087872

/-- `record[A293958(4*n+2)]` -/
def P1932356119397950216.Spec : Prop :=
  ∀ n, P1932356119397950216.a n = A087872 (n + 1)

end A087872

/-! ## A087872.P17100346506902681176

`record[A125256(8*n+5)]`
-/

namespace A087872.P17100346506902681176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125256 (8 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087872.P17100346506902681176

namespace A087872

/-- `record[A125256(8*n+5)]` -/
def P17100346506902681176.Spec : Prop :=
  ∀ n, P17100346506902681176.a n = A087872 (n + 1)

end A087872

/-! ## A087872.P11187656166658307530

`record[or(1, A293958(A016825(n)))]`
-/

namespace A087872.P11187656166658307530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A293958 (A016825 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087872.P11187656166658307530

namespace A087872

/-- `record[or(1, A293958(A016825(n)))]` -/
def P11187656166658307530.Spec : Prop :=
  ∀ n, P11187656166658307530.a n = A087872 (n + 1)

end A087872

/-! ## A087872.P10057545132552320699

`record[A125256(A016813(n+1))/A033999(n)]`
-/

namespace A087872.P10057545132552320699
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125256 (A016813 (n + 1)).toNat : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087872.P10057545132552320699

namespace A087872

/-- `record[A125256(A016813(n+1))/A033999(n)]` -/
def P10057545132552320699.Spec : Prop :=
  ∀ n, P10057545132552320699.a n = (A087872 (n + 1) : ℚ)

end A087872

/-! ## A087872.P11270252974924433574

`∩[A102083(2*n+1), A163251(n+2)]`
-/

namespace A087872.P11270252974924433574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102083 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163251 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087872.P11270252974924433574

namespace A087872

/-- `∩[A102083(2*n+1), A163251(n+2)]` -/
def P11270252974924433574.Spec : Prop :=
  ∀ n, (P11270252974924433574.a n : ℤ) = A087872 (n + 1)

end A087872

/-!
# A087874: a(n) = PrimePi(PrimePi(n-1)) + a(n - a(n-1)).

The programs for A087874, the canonical program `A087874.P4185785374237968443` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087874 has offset 1).

The definition of A087874 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000720(A000720(n))+a(n-a(n-1))` (program `A087874.P4185785374237968443`, by `A087874.P4185785374237968443.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087874.P4185785374237968443

`A000720(A000720(n))+a(n-a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087874

/-- `A000720(A000720(n))+a(n-a(n-1))` -/
def P4185785374237968443.Spec : Prop :=
  ∀ n, P4185785374237968443.a n = A087874 (n + 1)

theorem P4185785374237968443.correct : P4185785374237968443.Spec := by
  intro n
  simp only [A087874, Nat.add_sub_cancel]

end A087874

/-!
# A087875: a(n) = pi(n-pi(n-1)) + a(n - a(n-2)), where pi(x) = number of primes <= x.

The programs for A087875, the canonical program `A087875.P14848673002546549748` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087875 has offset 1).

The definition of A087875 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000720(n+1-A000720(n))+a(n-a(n-2))` (program `A087875.P14848673002546549748`, by `A087875.P14848673002546549748.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087875.P14848673002546549748

`A000720(n+1-A000720(n))+a(n-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087875

/-- `A000720(n+1-A000720(n))+a(n-a(n-2))` -/
def P14848673002546549748.Spec : Prop :=
  ∀ n, P14848673002546549748.a n = A087875 (n + 1)

theorem P14848673002546549748.correct : P14848673002546549748.Spec := by
  intro n
  simp only [A087875, Nat.add_sub_cancel]

end A087875

/-!
# A087876: a[n] =PrimePi[PrimePi[n-2]] + a[n - a[n-2]].

The programs for A087876, the canonical program `A087876.P2386149965091475468` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087876 has offset 1).

The definition of A087876 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000720(A000720(n-1))+a(n-a(n-2))` (program `A087876.P2386149965091475468`, by `A087876.P2386149965091475468.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087876.P2386149965091475468

`A000720(A000720(n-1))+a(n-a(n-2))` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087876

/-- `A000720(A000720(n-1))+a(n-a(n-2))` -/
def P2386149965091475468.Spec : Prop :=
  ∀ n, P2386149965091475468.a n = A087876 (n + 1)

theorem P2386149965091475468.correct : P2386149965091475468.Spec := by
  intro n
  simp only [A087876, Nat.add_sub_cancel]

end A087876

/-! ## A087876.P4374653648117668961

`∑[and(A210971(n+1), A254377(n))]`
-/

namespace A087876.P4374653648117668961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A210971 (n + 1)) (A254377 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087876.P4374653648117668961

namespace A087876

/-- `∑[and(A210971(n+1), A254377(n))]` -/
def P4374653648117668961.Spec : Prop :=
  ∀ n, P4374653648117668961.a n = A087876 (n + 1)

end A087876

/-! ## A087876.P18443863511047867398

`∑[A285301(A065883(A141213(n+8)))]`
-/

namespace A087876.P18443863511047867398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285301 (A065883 (A141213 (n + 8)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087876.P18443863511047867398

namespace A087876

/-- `∑[A285301(A065883(A141213(n+8)))]` -/
def P18443863511047867398.Spec : Prop :=
  ∀ n, P18443863511047867398.a n = A087876 (n + 1)

end A087876

/-!
# A087877: Primes of the form (4n+1)^2 + (4m)^2, m,n = 0, 1, 2, ...

The programs for A087877, there is no canonical definition to state claims against.
-/

/-! ## A087877.P13181035291288047384

`∩[A007519(n+1), A279392(n+1)]`
-/

namespace A087877.P13181035291288047384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P13181035291288047384

/-! ## A087877.P15855413351449895195

`∩[A045390(n+1), A279392(n+1)]`
-/

namespace A087877.P15855413351449895195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P15855413351449895195

/-! ## A087877.P1777206528033178216

`∩[A209544(n+1), A279392(n+1)]`
-/

namespace A087877.P1777206528033178216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P1777206528033178216

/-! ## A087877.P2926434902959218492

`∩[A242663(n+1), A279392(n+1)]`
-/

namespace A087877.P2926434902959218492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P2926434902959218492

/-! ## A087877.P11412588330334879533

`∩[A279392(n+1), A332227(n+1)]`
-/

namespace A087877.P11412588330334879533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332227 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P11412588330334879533

/-! ## A087877.P15399233207054460634

`∩[A279392(n+1), A332226(n+1)]`
-/

namespace A087877.P15399233207054460634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P15399233207054460634

/-! ## A087877.P17470342988902797624

`∩[A004625(n+1), A279392(n+1)]`
-/

namespace A087877.P17470342988902797624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P17470342988902797624

/-! ## A087877.P11147528837579571280

`∩[A263011(n+1), A279392(n+1)]`
-/

namespace A087877.P11147528837579571280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P11147528837579571280

/-! ## A087877.P7785221282523819651

`∩[A001132(n+1), A279392(n+1)]`
-/

namespace A087877.P7785221282523819651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P7785221282523819651

/-! ## A087877.P4039864728307633448

`∩[A038873(n+1), A279392(n+1)]`
-/

namespace A087877.P4039864728307633448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P4039864728307633448

/-! ## A087877.P15703010228084837703

`∩[A097958(n+1), A279392(n+1)]`
-/

namespace A087877.P15703010228084837703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P15703010228084837703

/-! ## A087877.P2896520598716900067

`∩[A033200(n+1), A279392(n+1)]`
-/

namespace A087877.P2896520598716900067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P2896520598716900067

/-! ## A087877.P16311479944366275534

`∩[A033203(n+1), A279392(n+1)]`
-/

namespace A087877.P16311479944366275534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P16311479944366275534

/-! ## A087877.P11500527982945666595

`∩[A055673(n+1), A279392(n+1)]`
-/

namespace A087877.P11500527982945666595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055673 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P11500527982945666595

/-! ## A087877.P5803101649809642840

`∩[A279392(n+1), A341784(n+1)]`
-/

namespace A087877.P5803101649809642840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P5803101649809642840

/-! ## A087877.P10508756312655647939

`∩[A270951(n+1), A279392(n+1)]`
-/

namespace A087877.P10508756312655647939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270951 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P10508756312655647939

/-! ## A087877.P14852592595960185884

`∩[A279392(n+1), A319040(n+1)]`
-/

namespace A087877.P14852592595960185884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P14852592595960185884

/-! ## A087877.P15150928087606232520

`∩[A279392(n+1), A366526(n+1)]`
-/

namespace A087877.P15150928087606232520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366526 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P15150928087606232520

/-! ## A087877.P11162502639551443175

`∩[A279392(n+1), A365082(n+1)]`
-/

namespace A087877.P11162502639551443175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P11162502639551443175

/-! ## A087877.P10710330267794235717

`∩[A045323(n+1), A279392(n+1)]`
-/

namespace A087877.P10710330267794235717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087877.P10710330267794235717

/-!
# A087878: Primes of the form (4n+3)^2 + (4m)^2, m,n = 0, 1, 2, ...

The programs for A087878, there is no canonical definition to state claims against.
-/

/-! ## A087878.P10533361542462168791

`∩[A007519(n+1), A279393(n+1)]`
-/

namespace A087878.P10533361542462168791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P10533361542462168791

/-! ## A087878.P9442839779569703583

`∩[A045390(n+1), A279393(n+1)]`
-/

namespace A087878.P9442839779569703583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P9442839779569703583

/-! ## A087878.P3605199209616614621

`∩[A209544(n+1), A279393(n+1)]`
-/

namespace A087878.P3605199209616614621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P3605199209616614621

/-! ## A087878.P18416572972385055972

`∩[A242663(n+1), A279393(n+1)]`
-/

namespace A087878.P18416572972385055972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P18416572972385055972

/-! ## A087878.P1937667807616409933

`∩[A279393(n+1), A332227(n+1)]`
-/

namespace A087878.P1937667807616409933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332227 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P1937667807616409933

/-! ## A087878.P6636938916752033875

`∩[A279393(n+1), A332226(n+1)]`
-/

namespace A087878.P6636938916752033875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P6636938916752033875

/-! ## A087878.P3279844843177504676

`∩[A004625(n+1), A279393(n+1)]`
-/

namespace A087878.P3279844843177504676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P3279844843177504676

/-! ## A087878.P2228242723748804231

`∩[A263011(n+1), A279393(n+1)]`
-/

namespace A087878.P2228242723748804231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P2228242723748804231

/-! ## A087878.P7688240931893986564

`∩[A001132(n+1), A279393(n+1)]`
-/

namespace A087878.P7688240931893986564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P7688240931893986564

/-! ## A087878.P148237235020397358

`∩[A038873(n+1), A279393(n+1)]`
-/

namespace A087878.P148237235020397358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P148237235020397358

/-! ## A087878.P13581127479696531809

`∩[A097958(n+1), A279393(n+1)]`
-/

namespace A087878.P13581127479696531809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P13581127479696531809

/-! ## A087878.P7498961292372404334

`∩[A033200(n+1), A279393(n+1)]`
-/

namespace A087878.P7498961292372404334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P7498961292372404334

/-! ## A087878.P17412902701938955360

`∩[A033203(n+1), A279393(n+1)]`
-/

namespace A087878.P17412902701938955360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P17412902701938955360

/-! ## A087878.P13243621366423579097

`∩[A055673(n+1), A279393(n+1)]`
-/

namespace A087878.P13243621366423579097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055673 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P13243621366423579097

/-! ## A087878.P10098067171056426679

`∩[A279393(n+1), A341784(n+1)]`
-/

namespace A087878.P10098067171056426679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P10098067171056426679

/-! ## A087878.P2624686364827533211

`∩[A270951(n+1), A279393(n+1)]`
-/

namespace A087878.P2624686364827533211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270951 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P2624686364827533211

/-! ## A087878.P14313590893396261238

`∩[A279393(n+1), A319040(n+1)]`
-/

namespace A087878.P14313590893396261238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P14313590893396261238

/-! ## A087878.P2194082835922476807

`∩[A045323(n+1), A279393(n+1)]`
-/

namespace A087878.P2194082835922476807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P2194082835922476807

/-! ## A087878.P17291315651235130184

`∩[A045419(n+1), A279393(n+1)]`
-/

namespace A087878.P17291315651235130184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P17291315651235130184

/-! ## A087878.P10125999777394110229

`∩[A155561(n+1), A279393(n+1)]`
-/

namespace A087878.P10125999777394110229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087878.P10125999777394110229

/-!
# A087879: Primes of the form (4k+1)^2 + (4m+2)^2, k,m >= 0.

The programs for A087879, there is no canonical definition to state claims against.
-/

/-! ## A087879.P8581677522851094647

`∩[A007521(1+n), A279393(n+1)]`
-/

namespace A087879.P8581677522851094647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007521 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P8581677522851094647

/-! ## A087879.P3994487622551882141

`∩[A045366(n+1), A279393(n+1)]`
-/

namespace A087879.P3994487622551882141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045366 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P3994487622551882141

/-! ## A087879.P10861239595158204610

`∩[A004627(n+1), A279393(n+1)]`
-/

namespace A087879.P10861239595158204610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P10861239595158204610

/-! ## A087879.P8348687799820262646

`∩[A003628(n+1), A279393(n+1)]`
-/

namespace A087879.P8348687799820262646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P8348687799820262646

/-! ## A087879.P1422567444678283631

`∩[A045355(n+1), A279393(n+1)]`
-/

namespace A087879.P1422567444678283631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045355 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P1422567444678283631

/-! ## A087879.P13523744118644171224

`∩[A228228(n+1), A279393(n+1)]`
-/

namespace A087879.P13523744118644171224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P13523744118644171224

/-! ## A087879.P10334425987401189348

`∩[A003629(n+1), A279393(n+1)]`
-/

namespace A087879.P10334425987401189348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P10334425987401189348

/-! ## A087879.P6282638721332239395

`∩[A042999(n+1), A279393(n+1)]`
-/

namespace A087879.P6282638721332239395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P6282638721332239395

/-! ## A087879.P1678203671063572420

`∩[A175865(n+1), A279393(n+1)]`
-/

namespace A087879.P1678203671063572420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P1678203671063572420

/-! ## A087879.P11276332372098462215

`∩[A279393(n+1), A319041(n+1)]`
-/

namespace A087879.P11276332372098462215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P11276332372098462215

/-! ## A087879.P319349045880000483

`∩[A270699(n+1), A279393(n+1)]`
-/

namespace A087879.P319349045880000483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P319349045880000483

/-! ## A087879.P14371107453245953698

`∩[A042987(n+1), A279393(n+1)]`
-/

namespace A087879.P14371107453245953698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P14371107453245953698

/-! ## A087879.P13981158668555477045

`∩[A045395(n+1), A279393(n+1)]`
-/

namespace A087879.P13981158668555477045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P13981158668555477045

/-! ## A087879.P18193559671022297846

`∩[A004770(n+1), A279393(n+1)]`
-/

namespace A087879.P18193559671022297846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P18193559671022297846

/-! ## A087879.P12992239933309111165

`∩[A055045(n+1), A279393(n+1)]`
-/

namespace A087879.P12992239933309111165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055045 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P12992239933309111165

/-! ## A087879.P5731872911496682743

`∩[A269819(n+1), A279393(n+1)]`
-/

namespace A087879.P5731872911496682743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P5731872911496682743

/-! ## A087879.P13997445186968484043

`∩[A227146(n+1), A279393(n+1)]`
-/

namespace A087879.P13997445186968484043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227146 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P13997445186968484043

/-! ## A087879.P2871671539468141384

`∩[A180636(n+1), A279393(n+1)]`
-/

namespace A087879.P2871671539468141384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P2871671539468141384

/-! ## A087879.P18256869352108928523

`∩[A047436(n+1), A279393(n+1)]`
-/

namespace A087879.P18256869352108928523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P18256869352108928523

/-! ## A087879.P15963677576420666472

`∩[A047550(n+1), A279393(n+1)]`
-/

namespace A087879.P15963677576420666472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087879.P15963677576420666472

/-!
# A087880: Primes of the form (4n+3)^2 + (4m+2)^2, m,n = 0, 1, 2, ...

The programs for A087880, there is no canonical definition to state claims against.
-/

/-! ## A087880.P9643977315740479130

`∩[A007521(n+1), A279392(n+1)]`
-/

namespace A087880.P9643977315740479130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P9643977315740479130

/-! ## A087880.P11630362899144138544

`∩[A045366(n+1), A279392(n+1)]`
-/

namespace A087880.P11630362899144138544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045366 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P11630362899144138544

/-! ## A087880.P5766099256162078704

`∩[A004627(n+1), A279392(n+1)]`
-/

namespace A087880.P5766099256162078704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P5766099256162078704

/-! ## A087880.P13123086874459878452

`∩[A003628(n+1), A279392(n+1)]`
-/

namespace A087880.P13123086874459878452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P13123086874459878452

/-! ## A087880.P7528713176358813180

`∩[A045355(n+1), A279392(n+1)]`
-/

namespace A087880.P7528713176358813180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045355 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P7528713176358813180

/-! ## A087880.P8434890052461232474

`∩[A228228(n+1), A279392(n+1)]`
-/

namespace A087880.P8434890052461232474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P8434890052461232474

/-! ## A087880.P14990005207818338041

`∩[A003629(n+1), A279392(n+1)]`
-/

namespace A087880.P14990005207818338041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P14990005207818338041

/-! ## A087880.P12605790440638509196

`∩[A042999(n+1), A279392(n+1)]`
-/

namespace A087880.P12605790440638509196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P12605790440638509196

/-! ## A087880.P16925741802541960078

`∩[A175865(n+1), A279392(n+1)]`
-/

namespace A087880.P16925741802541960078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P16925741802541960078

/-! ## A087880.P11876885369364113657

`∩[A279392(n+1), A319041(n+1)]`
-/

namespace A087880.P11876885369364113657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P11876885369364113657

/-! ## A087880.P10335466831991591813

`∩[A270699(n+1), A279392(n+1)]`
-/

namespace A087880.P10335466831991591813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P10335466831991591813

/-! ## A087880.P10888951745735630415

`∩[A042987(n+1), A279392(n+1)]`
-/

namespace A087880.P10888951745735630415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P10888951745735630415

/-! ## A087880.P17590588135584383151

`∩[A045395(n+1), A279392(n+1)]`
-/

namespace A087880.P17590588135584383151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P17590588135584383151

/-! ## A087880.P1645401861326279174

`∩[A004770(n+1), A279392(n+1)]`
-/

namespace A087880.P1645401861326279174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P1645401861326279174

/-! ## A087880.P2984828833229127275

`∩[A055045(n+1), A279392(n+1)]`
-/

namespace A087880.P2984828833229127275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055045 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P2984828833229127275

/-! ## A087880.P2968217017034773410

`∩[A269819(n+1), A279392(n+1)]`
-/

namespace A087880.P2968217017034773410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P2968217017034773410

/-! ## A087880.P5754099883363682407

`∩[A227146(n+1), A279392(n+1)]`
-/

namespace A087880.P5754099883363682407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227146 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P5754099883363682407

/-! ## A087880.P4443709954156976876

`∩[A180636(n+1), A279392(n+1)]`
-/

namespace A087880.P4443709954156976876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P4443709954156976876

/-! ## A087880.P11816136440735433756

`∩[A047436(n+1), A279392(n+1)]`
-/

namespace A087880.P11816136440735433756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P11816136440735433756

/-! ## A087880.P6441429776396735416

`∩[A047550(n+1), A279392(n+1)]`
-/

namespace A087880.P6441429776396735416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087880.P6441429776396735416

/-!
# A087881: a(n) = prime(prime(n-1)) + primepi(n - primepi(n-1)).

The programs for A087881, the canonical program `A087881.P4629098901592551969` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087881 has offset 2).

The definition of A087881 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000040(n+1))+A000720(n+2-A000720(n+1))` (program `A087881.P4629098901592551969`, by `A087881.P4629098901592551969.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087881.P4629098901592551969

`A000040(A000040(n+1))+A000720(n+2-A000720(n+1))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087881

/-- `A000040(A000040(n+1))+A000720(n+2-A000720(n+1))` -/
def P4629098901592551969.Spec : Prop :=
  ∀ n, P4629098901592551969.a n = A087881 (n + 2)

theorem P4629098901592551969.correct : P4629098901592551969.Spec := by
  intro n
  simp only [A087881, Nat.add_sub_cancel]

end A087881

/-! ## A087881.P8221919775308187836

`ceil(acot(n))²*A087883(n+2)`
-/

namespace A087881.P8221919775308187836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (n : ℝ)⌉ ^ 2 * A087883 (n + 2)

end

end A087881.P8221919775308187836

namespace A087881

/-- `ceil(acot(n))²*A087883(n+2)` -/
def P8221919775308187836.Spec : Prop :=
  ∀ n, P8221919775308187836.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P11594179242959063139

`xor(A020761(n), A087883(n+2))`
-/

namespace A087881.P11594179242959063139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A020761 n) (A087883 (n + 2))

end

end A087881.P11594179242959063139

namespace A087881

/-- `xor(A020761(n), A087883(n+2))` -/
def P11594179242959063139.Spec : Prop :=
  ∀ n, P11594179242959063139.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P11321226835936746519

`A054977(n)²*A087883(n+2)`
-/

namespace A087881.P11321226835936746519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n ^ 2 * A087883 (n + 2)

end

end A087881.P11321226835936746519

namespace A087881

/-- `A054977(n)²*A087883(n+2)` -/
def P11321226835936746519.Spec : Prop :=
  ∀ n, P11321226835936746519.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P3094216018708252558

`A087883(n+2)+3*A000007(n)`
-/

namespace A087881.P3094216018708252558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087883 (n + 2) + 3 * A000007 n

end

end A087881.P3094216018708252558

namespace A087881

/-- `A087883(n+2)+3*A000007(n)` -/
def P3094216018708252558.Spec : Prop :=
  ∀ n, P3094216018708252558.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P3302791064138355445

`gcd(2, A000040(n+1))²*A087883(n+2)`
-/

namespace A087881.P3302791064138355445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000040 (n + 1)) ^ 2 : ℤ) * A087883 (n + 2)

end

end A087881.P3302791064138355445

namespace A087881

/-- `gcd(2, A000040(n+1))²*A087883(n+2)` -/
def P3302791064138355445.Spec : Prop :=
  ∀ n, P3302791064138355445.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P4879434696227145718

`gcd(4, p?[A000010(n+1)+n])²*A087883(n+2)`
-/

namespace A087881.P4879434696227145718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 4 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) ^ 2 : ℤ) * A087883 (n + 2)

end

end A087881.P4879434696227145718

namespace A087881

/-- `gcd(4, p?[A000010(n+1)+n])²*A087883(n+2)` -/
def P4879434696227145718.Spec : Prop :=
  ∀ n, P4879434696227145718.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P18207050559525440882

`A014963(A016825(n))²*A087883(n+2)`
-/

namespace A087881.P18207050559525440882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A016825 n).toNat ^ 2 * A087883 (n + 2)

end

end A087881.P18207050559525440882

namespace A087881

/-- `A014963(A016825(n))²*A087883(n+2)` -/
def P18207050559525440882.Spec : Prop :=
  ∀ n, P18207050559525440882.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P15546102531072643120

`A178915(A087883(2+n))`
-/

namespace A087881.P15546102531072643120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178915 (A087883 (2 + n)).toNat

end

end A087881.P15546102531072643120

namespace A087881

/-- `A178915(A087883(2+n))` -/
def P15546102531072643120.Spec : Prop :=
  ∀ n, P15546102531072643120.a n = A087881 (n + 2)

end A087881

/-! ## A087881.P16886548219673357003

`A339918(A151933(n))+A087883(n+2)`
-/

namespace A087881.P16886548219673357003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339918 (A151933 n).toNat + A087883 (n + 2)

end

end A087881.P16886548219673357003

namespace A087881

/-- `A339918(A151933(n))+A087883(n+2)` -/
def P16886548219673357003.Spec : Prop :=
  ∀ n, P16886548219673357003.a n = A087881 (n + 2)

end A087881

/-!
# A087882: a(n) = prime(abs(n-prime(n-1))) + primepi(n-primepi(n-2)).

The programs for A087882, the canonical program `A087882.P5918877653636182209` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087882 has offset 4).

The definition of A087882 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(abs(n+4-A000040(n+3)))+A000720(n+4-A000720(n+2))` (program `A087882.P5918877653636182209`, by `A087882.P5918877653636182209.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087882.P5918877653636182209

`A000040(abs(n+4-A000040(n+3)))+A000720(n+4-A000720(n+2))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087882

/-- `A000040(abs(n+4-A000040(n+3)))+A000720(n+4-A000720(n+2))` -/
def P5918877653636182209.Spec : Prop :=
  ∀ n, P5918877653636182209.a n = A087882 (n + 4)

theorem P5918877653636182209.correct : P5918877653636182209.Spec := by
  intro n
  simp only [A087882, Nat.add_sub_cancel]

end A087882

/-!
# A087883: a(n) = PrimePi[n-PrimePi[n-1]] + Prime[Abs[n - Prime[n-2]]].

The programs for A087883, there is no canonical definition to state claims against.
-/

/-! ## A087883.P17581368355123677997

`A087881(3^C(a(n-1), 68)+n)` with `a(0)=1, a(1)=1`
-/

namespace A087883.P17581368355123677997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A087881 (3 ^ Nat.choose (a (n - 1)).toNat 68 + n)

end

end A087883.P17581368355123677997

/-!
# A087884: a(n) = primepi(primepi(n-1)) + prime(abs(n - prime(n-1))).

The programs for A087884, the canonical program `A087884.P16926001916870333368` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087884 has offset 4).

The definition of A087884 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000720(A000720(n+3))+A000040(abs(n+4-A000040(n+3)))` (program `A087884.P16926001916870333368`, by `A087884.P16926001916870333368.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087884.P16926001916870333368

`A000720(A000720(n+3))+A000040(abs(n+4-A000040(n+3)))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087884

/-- `A000720(A000720(n+3))+A000040(abs(n+4-A000040(n+3)))` -/
def P16926001916870333368.Spec : Prop :=
  ∀ n, P16926001916870333368.a n = A087884 (n + 4)

theorem P16926001916870333368.correct : P16926001916870333368.Spec := by
  intro n
  simp only [A087884, Nat.add_sub_cancel]

end A087884

/-! ## A087884.P18224836935542005692

`A008578(A014689(n+3))+A000720(A000720(n+3))`
-/

namespace A087884.P18224836935542005692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A014689 (n + 3)).toNat + A000720 (A000720 (n + 3)).toNat

end

end A087884.P18224836935542005692

namespace A087884

/-- `A008578(A014689(n+3))+A000720(A000720(n+3))` -/
def P18224836935542005692.Spec : Prop :=
  ∀ n, P18224836935542005692.a n = A087884 (n + 4)

end A087884

/-!
# A087885: Numbers k such that 5^k + 2 is a prime.

The programs for A087885, there is no canonical definition to state claims against.
-/

/-! ## A087885.P6634345567359459732

`lt[A013599(n), 3]`
-/

namespace A087885.P6634345567359459732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013599 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A087885.P6634345567359459732

/-! ## A087885.P12720739762969404273

`eq[2, A013599(A028310(n))]`
-/

namespace A087885.P12720739762969404273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013599 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A087885.P12720739762969404273

/-!
# A087886: Numbers k such that 29^k + 2 is prime.

The programs for A087886, there is no canonical definition to state claims against.
-/

/-! ## A087886.P1648458163702613539

`eq[A310642(n), A310645(A001065(n+1))]`
-/

namespace A087886.P1648458163702613539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310645 (A001065 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087886.P1648458163702613539

/-!
# A087887: a(n) = 18*n^3 + 6*n^2.

The programs for A087887, the canonical program `A087887.P10011487220671445220` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087887 has offset 0).

The definition of A087887 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `18*n^3+6*n²` (program `A087887.P10011487220671445220`, by `A087887.P10011487220671445220.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087887.P10011487220671445220

`18*n^3+6*n²`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087887

/-- `18*n^3+6*n²` -/
def P10011487220671445220.Spec : Prop :=
  ∀ n, (P10011487220671445220.a n : ℤ) = A087887 n

theorem P10011487220671445220.correct : P10011487220671445220.Spec := by
  intro n
  simp only [A087887]

end A087887

/-! ## A087887.P3604043708799194187

`ogf((24x+72x^2+12x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A087887.P3604043708799194187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24, 72, 12] [1, -4, 6, -4, 1] n

end

end A087887.P3604043708799194187

namespace A087887

/-- `ogf((24x+72x^2+12x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3604043708799194187.Spec : Prop :=
  ∀ n, P3604043708799194187.a n = A087887 n

/-- Found by the tactic `generating_function`. -/
theorem P3604043708799194187.correct : P3604043708799194187.Spec := by
  sequence_tactic Tactics.generating_function [A087887] [A087887.P3604043708799194187.a, A087887.P10011487220671445220.a] [] {numerator := [0, 24, 72, 12], denominator := [1, -4, 6, -4, 1], expansion := "program", features := []}

end A087887

/-! ## A087887.P4182688173457892740

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=24, a(2)=168, a(3)=540`
-/

namespace A087887.P4182688173457892740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 24, 168, 540] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A087887.P4182688173457892740

namespace A087887

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P4182688173457892740.Spec : Prop :=
  ∀ n, P4182688173457892740.a n = A087887 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4182688173457892740.correct : P4182688173457892740.Spec := by
  sequence_tactic Tactics.recursion_induction [A087887] [A087887.P4182688173457892740.a, A087887.P10011487220671445220.a] [] {seeds := 4, shifts := [1, 2, 3, 4], recursive := "program"}

end A087887

/-! ## A087887.P3181450553498177435

`2*A085409(n)`
-/

namespace A087887.P3181450553498177435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A085409 n

end

end A087887.P3181450553498177435

namespace A087887

/-- `2*A085409(n)` -/
def P3181450553498177435.Spec : Prop :=
  ∀ n, P3181450553498177435.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P3181450553498177435.correct : P3181450553498177435.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P3181450553498177435.a, A087887.P10011487220671445220.a] [A085409, A085409.P4278820891763862298.a] {features := []}

end A087887

/-! ## A087887.P4215127320433895

`6*A294315(n)`
-/

namespace A087887.P4215127320433895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A294315 n

end

end A087887.P4215127320433895

namespace A087887

/-- `6*A294315(n)` -/
def P4215127320433895.Spec : Prop :=
  ∀ n, P4215127320433895.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P4215127320433895.correct : P4215127320433895.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P4215127320433895.a, A087887.P10011487220671445220.a] [A294315, A294315.P3866111110080714343.a] {features := []}

end A087887

/-! ## A087887.P14020942018649012744

`A033581(n)*A016777(n)`
-/

namespace A087887.P14020942018649012744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n * A016777 n

end

end A087887.P14020942018649012744

namespace A087887

/-- `A033581(n)*A016777(n)` -/
def P14020942018649012744.Spec : Prop :=
  ∀ n, P14020942018649012744.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P14020942018649012744.correct : P14020942018649012744.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P14020942018649012744.a, A087887.P10011487220671445220.a] [A016777, A016777.P9931792138852554157.a, A033581, A033581.P13583599227635646969.a] {features := []}

end A087887

/-! ## A087887.P13438877859599288928

`2*C(2*n+1+n, 2)*2*n`
-/

namespace A087887.P13438877859599288928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (2 * n + 1 + n) 2 * (2 * n)

end

end A087887.P13438877859599288928

namespace A087887

/-- `2*C(2*n+1+n, 2)*2*n` -/
def P13438877859599288928.Spec : Prop :=
  ∀ n, (P13438877859599288928.a n : ℤ) = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P13438877859599288928.correct : P13438877859599288928.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P13438877859599288928.a, A087887.P10011487220671445220.a] [] {features := ["choose"]}

end A087887

/-! ## A087887.P12166950937951840893

`n*A045946(n)`
-/

namespace A087887.P12166950937951840893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A045946 n

end

end A087887.P12166950937951840893

namespace A087887

/-- `n*A045946(n)` -/
def P12166950937951840893.Spec : Prop :=
  ∀ n, P12166950937951840893.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P12166950937951840893.correct : P12166950937951840893.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P12166950937951840893.a, A087887.P10011487220671445220.a] [A045946, A045946.P9467780037797056746.a] {features := []}

end A087887

/-! ## A087887.P13796427579604442889

`n*(A081272(n)-1)`
-/

namespace A087887.P13796427579604442889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A081272 n - 1)

end

end A087887.P13796427579604442889

namespace A087887

/-- `n*(A081272(n)-1)` -/
def P13796427579604442889.Spec : Prop :=
  ∀ n, P13796427579604442889.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P13796427579604442889.correct : P13796427579604442889.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P13796427579604442889.a, A087887.P10011487220671445220.a] [A081272, A081272.P2942107853835122224.a] {features := []}

end A087887

/-! ## A087887.P8980554689919575718

`2*n*A045945(n)`
-/

namespace A087887.P8980554689919575718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A045945 n)

end

end A087887.P8980554689919575718

namespace A087887

/-- `2*n*A045945(n)` -/
def P8980554689919575718.Spec : Prop :=
  ∀ n, P8980554689919575718.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P8980554689919575718.correct : P8980554689919575718.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P8980554689919575718.a, A087887.P10011487220671445220.a] [A045945, A045945.P14001929662270589613.a] {features := []}

end A087887

/-! ## A087887.P1239652997430346939

`3*n*A033580(n)`
-/

namespace A087887.P1239652997430346939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℤ) * A033580 n)

end

end A087887.P1239652997430346939

namespace A087887

/-- `3*n*A033580(n)` -/
def P1239652997430346939.Spec : Prop :=
  ∀ n, P1239652997430346939.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P1239652997430346939.correct : P1239652997430346939.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P1239652997430346939.a, A087887.P10011487220671445220.a] [A033580, A033580.P10508890947649140634.a] {features := []}

end A087887

/-! ## A087887.P3594806215142850649

`4*n*A081266(n)`
-/

namespace A087887.P3594806215142850649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) * A081266 n)

end

end A087887.P3594806215142850649

namespace A087887

/-- `4*n*A081266(n)` -/
def P3594806215142850649.Spec : Prop :=
  ∀ n, P3594806215142850649.a n = A087887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3594806215142850649.correct : P3594806215142850649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087887] [A087887.P3594806215142850649.a, A087887.P10011487220671445220.a] [A081266, A081266.P4675071685135098826.a]

end A087887

/-! ## A087887.P10391384965487253795

`n²*A063136(n+1)`
-/

namespace A087887.P10391384965487253795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A063136 (n + 1)

end

end A087887.P10391384965487253795

namespace A087887

/-- `n²*A063136(n+1)` -/
def P10391384965487253795.Spec : Prop :=
  ∀ n, P10391384965487253795.a n = A087887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10391384965487253795.correct : P10391384965487253795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087887] [A087887.P10391384965487253795.a, A087887.P10011487220671445220.a] [A063136, A063136.P6380083900433685356.a]

end A087887

/-! ## A087887.P3830340605867790640

`(A017209(n)-1)*2*n²`
-/

namespace A087887.P3830340605867790640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A017209 n - 1) * (2 * n ^ 2 : ℤ)

end

end A087887.P3830340605867790640

namespace A087887

/-- `(A017209(n)-1)*2*n²` -/
def P3830340605867790640.Spec : Prop :=
  ∀ n, P3830340605867790640.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P3830340605867790640.correct : P3830340605867790640.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P3830340605867790640.a, A087887.P10011487220671445220.a] [A017209, A017209.P14094936957545695605.a] {features := []}

end A087887

/-! ## A087887.P9231558777273183557

`8*n*A000217(3*n)/2`
-/

namespace A087887.P9231558777273183557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * n : ℤ) * A000217 (3 * n) : ℚ) / 2

end

end A087887.P9231558777273183557

namespace A087887

/-- `8*n*A000217(3*n)/2` -/
def P9231558777273183557.Spec : Prop :=
  ∀ n, P9231558777273183557.a n = (A087887 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9231558777273183557.correct : P9231558777273183557.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P9231558777273183557.a, A087887.P10011487220671445220.a] [A000217, A000217.P10269402890581615239.a] {features := ["choose"]}

end A087887

/-! ## A087887.P5419525661678233782

`-(Δ[(1-n)*n²]*A008458(n))`
-/

namespace A087887.P5419525661678233782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((f1 (n + 1) - f1 n) * A008458 n)

end

end A087887.P5419525661678233782

namespace A087887

/-- `-(Δ[(1-n)*n²]*A008458(n))` -/
def P5419525661678233782.Spec : Prop :=
  ∀ n, P5419525661678233782.a n = A087887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5419525661678233782.correct : P5419525661678233782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087887] [A087887.P5419525661678233782.f1, A087887.P5419525661678233782.a, A087887.P10011487220671445220.a] [A008458, A008458.P7339383310184415644.a]

end A087887

/-! ## A087887.P1714979732958343122

`A005449(n)*A008594(n)`
-/

namespace A087887.P1714979732958343122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 n * A008594 n

end

end A087887.P1714979732958343122

namespace A087887

/-- `A005449(n)*A008594(n)` -/
def P1714979732958343122.Spec : Prop :=
  ∀ n, P1714979732958343122.a n = A087887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1714979732958343122.correct : P1714979732958343122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087887] [A087887.P1714979732958343122.a, A087887.P10011487220671445220.a] [A005449, A005449.P12864083839943164145.a, A008594, A008594.P9877215682521385096.a]

end A087887

/-! ## A087887.P5057763481084228612

`A001105(n)*A017197(n)`
-/

namespace A087887.P5057763481084228612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n * A017197 n

end

end A087887.P5057763481084228612

namespace A087887

/-- `A001105(n)*A017197(n)` -/
def P5057763481084228612.Spec : Prop :=
  ∀ n, P5057763481084228612.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P5057763481084228612.correct : P5057763481084228612.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P5057763481084228612.a, A087887.P10011487220671445220.a] [A001105, A001105.P6098599260439307493.a, A017197, A017197.P8201470797211874866.a] {features := []}

end A087887

/-! ## A087887.P13459257678782269852

`A008486(n)*A033580(n)`
-/

namespace A087887.P13459257678782269852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n * A033580 n

end

end A087887.P13459257678782269852

namespace A087887

/-- `A008486(n)*A033580(n)` -/
def P13459257678782269852.Spec : Prop :=
  ∀ n, P13459257678782269852.a n = A087887 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13459257678782269852.correct : P13459257678782269852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087887] [A087887.P13459257678782269852.a, A087887.P10011487220671445220.a] [A008486, A008486.P11623131867527198563.a, A033580, A033580.P10508890947649140634.a]

end A087887

/-! ## A087887.P18397677932257217117

`A008585(n)*A033580(n)`
-/

namespace A087887.P18397677932257217117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n * A033580 n

end

end A087887.P18397677932257217117

namespace A087887

/-- `A008585(n)*A033580(n)` -/
def P18397677932257217117.Spec : Prop :=
  ∀ n, P18397677932257217117.a n = A087887 n

/-- Found by the tactic `unfold_references`. -/
theorem P18397677932257217117.correct : P18397677932257217117.Spec := by
  sequence_tactic Tactics.unfold_references [A087887] [A087887.P18397677932257217117.a, A087887.P10011487220671445220.a] [A008585, A008585.P13732812384316341435.a, A033580, A033580.P10508890947649140634.a] {features := []}

end A087887

/-!
# A087888: Given a sequence u consisting just of 1's and 2's, let f(u)(n) be the length of n-th run. Then we may define a sequence u = {a(n)} by a(n)=f^(n-1)(u)(1) (starting with n=1).

The programs for A087888, there is no canonical definition to state claims against.
-/

/-! ## A087888.P4381983790796753694

`runs[A087889(n+1)]`
-/

namespace A087888.P4381983790796753694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087889 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A087888.P4381983790796753694

/-! ## A087888.P17354272696609576865

`A087889(A293727(n+1))`
-/

namespace A087888.P17354272696609576865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087889 (A293727 (n + 1)).toNat

end

end A087888.P17354272696609576865

/-! ## A087888.P11695343679564816871

`A378304(A112819(n+2))`
-/

namespace A087888.P11695343679564816871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378304 (A112819 (n + 2)).toNat

end

end A087888.P11695343679564816871

/-! ## A087888.P13950913045131232776

`A379704(A311730(n))`
-/

namespace A087888.P13950913045131232776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379704 (A311730 n).toNat

end

end A087888.P13950913045131232776

/-! ## A087888.P4644982733474796911

`A143589(A110429(n))`
-/

namespace A087888.P4644982733474796911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143589 (A110429 (n + 100)).toNat

end

end A087888.P4644982733474796911

/-!
# A087889: Given a sequence u consisting just of 1's and 2's, let f(u)(n) be the length of n-th run. Then we may define a sequence u = {a(n)} by a(n)=f^(n-1)(u)(1) (starting with n=1).

The programs for A087889, there is no canonical definition to state claims against.
-/

/-! ## A087889.P14332762416110000075

`A049710(838+n)`
-/

namespace A087889.P14332762416110000075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049710 (838 + n)

end

end A087889.P14332762416110000075

/-! ## A087889.P15044113293625019207

`A088569(838+n)`
-/

namespace A087889.P15044113293625019207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088569 (838 + n)

end

end A087889.P15044113293625019207

/-! ## A087889.P231631094474913035

`A245936(eq[0, (n+1)*a(floor(n/3))²%3]+2)` with `a(0)=1`
-/

namespace A087889.P231631094474913035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  (n + 1) * (f2 ⌊(n : ℚ) / 3⌋.toNat ^ 2 % 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245936 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2)

end

end A087889.P231631094474913035

/-! ## A087889.P2201051974726702347

`A374196(A156810(n))`
-/

namespace A087889.P2201051974726702347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374196 (A156810 n).toNat

end

end A087889.P2201051974726702347

/-!
# A087890: Given a sequence u consisting just of 1's and 2's, let f(u)(n) be the length of n-th run. Then we may define a sequence u = {a(n)} by a(n)=f^(n-1)(u)(1) (starting with n=1).

The programs for A087890, there is no canonical definition to state claims against.
-/

/-! ## A087890.P2100507265778822297

`A022303(n+26)`
-/

namespace A087890.P2100507265778822297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022303 (n + 26)

end

end A087890.P2100507265778822297

/-! ## A087890.P8434737325919431770

`A006928(n+29)`
-/

namespace A087890.P8434737325919431770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006928 (n + 29)

end

end A087890.P8434737325919431770

/-! ## A087890.P14175397638239876657

`A078880(n+29)`
-/

namespace A087890.P14175397638239876657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078880 (n + 29)

end

end A087890.P14175397638239876657

/-! ## A087890.P3949036427786680765

`A000002(30+n)`
-/

namespace A087890.P3949036427786680765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (30 + n)

end

end A087890.P3949036427786680765

/-! ## A087890.P13741567230920647561

`A025142(n+63)`
-/

namespace A087890.P13741567230920647561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025142 (n + 63)

end

end A087890.P13741567230920647561

/-!
# A087891: Number of nonsquarefree terms in 3x+1 trajectory started at n.

The programs for A087891, there is no canonical definition to state claims against.
-/

/-! ## A087891.P10459287384932450184

`A008908(1+n)-A078372(n+1)`
-/

namespace A087891.P10459287384932450184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (1 + n) - A078372 (n + 1)

end

end A087891.P10459287384932450184

/-! ## A087891.P10919257409471499514

`A006577(n+1)+1-A078372(n+1)`
-/

namespace A087891.P10919257409471499514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1) + (1 - A078372 (n + 1))

end

end A087891.P10919257409471499514

/-! ## A087891.P17211008396490041963

`A058261(n)/(n+1)+1-A078372(n+1)`
-/

namespace A087891.P17211008396490041963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058261 n : ℚ) / (n + 1 : ℚ) + 1 - (A078372 (n + 1) : ℚ)

end

end A087891.P17211008396490041963

/-! ## A087891.P1558400716024253803

`∑[A153330(A028310(n))]-A078372(n+1)`
-/

namespace A087891.P1558400716024253803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153330 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A078372 (n + 1)

end

end A087891.P1558400716024253803

/-! ## A087891.P1978082512841460900

`A006577(n+1)-A023443(A078372(n+1))`
-/

namespace A087891.P1978082512841460900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1) - A023443 (A078372 (n + 1)).toNat

end

end A087891.P1978082512841460900

/-! ## A087891.P4348243903050051812

`A158799(n)+A139399(n+1)-A078372(n+1)`
-/

namespace A087891.P4348243903050051812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158799 n + A139399 (n + 1) - A078372 (n + 1)

end

end A087891.P4348243903050051812

/-! ## A087891.P16799570720070420157

`A076228(n+1)+A213204(n+1)-A078372(n+1)`
-/

namespace A087891.P16799570720070420157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076228 (n + 1) + (A213204 (n + 1) - A078372 (n + 1))

end

end A087891.P16799570720070420157

/-! ## A087891.P1041775528643525418

`A006577(A005843(n+1))-A078372(n+1)`
-/

namespace A087891.P1041775528643525418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (A005843 (n + 1)).toNat - A078372 (n + 1)

end

end A087891.P1041775528643525418

/-! ## A087891.P2275972202517192556

`A139399(8*(n+1))-A078372(n+1)`
-/

namespace A087891.P2275972202517192556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (8 * (n + 1)) - A078372 (n + 1)

end

end A087891.P2275972202517192556

/-!
# A087893: Number of numbers m satisfying 1 < m < n such that m^2 == m (mod n).

The programs for A087893, the canonical program `A087893.P1620676083158597727` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087893 has offset 1).

The definition of A087893 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087893.P1620676083158597727

`lcm(2, ∏{e}[n+1, 2*(-1)^#])-2`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087893

/-- `lcm(2, ∏{e}[n+1, 2*(-1)^#])-2` -/
def P1620676083158597727.Spec : Prop :=
  ∀ n, P1620676083158597727.a n = A087893 (n + 1)

theorem P1620676083158597727.correct : P1620676083158597727.Spec := by
  intro n
  simp only [A087893, Nat.add_sub_cancel]

end A087893

/-! ## A087893.P8062231908650063307

`(2^∑{p}[n+1, ceil(1/#)]-2)%(2^∑{p}[n+1, ceil(1/#)])`
-/

namespace A087893.P8062231908650063307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉ : ℤ) - 2)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f2 n), ⌈1 / (p : ℚ)⌉ : ℤ)))

end

end A087893.P8062231908650063307

namespace A087893

/-- `(2^∑{p}[n+1, ceil(1/#)]-2)%(2^∑{p}[n+1, ceil(1/#)])` -/
def P8062231908650063307.Spec : Prop :=
  ∀ n, P8062231908650063307.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P2569528559458066207

`(ceil(∏{e}[n+1, 2-#/(n+1)])-2)%ceil(∏{e}[n+1, 2-#/(n+1)])`
-/

namespace A087893.P2569528559458066207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈∏ p ∈ Nat.primeFactors (f1 n), (2 - (Nat.factorization (f1 n) p : ℚ) / (n + 1 : ℚ))⌉ - 2) ⌈∏ p ∈ Nat.primeFactors (f2 n), (2 - (Nat.factorization (f2 n) p : ℚ) / (n + 1 : ℚ))⌉

end

end A087893.P2569528559458066207

namespace A087893

/-- `(ceil(∏{e}[n+1, 2-#/(n+1)])-2)%ceil(∏{e}[n+1, 2-#/(n+1)])` -/
def P2569528559458066207.Spec : Prop :=
  ∀ n, P2569528559458066207.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P12847462372228270237

`(floor(∏{p}[n+1, #/(2*n+1)+2])-2)%floor(∏{p}[n+1, #/(2*n+1)+2])`
-/

namespace A087893.P12847462372228270237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌊∏ p ∈ Nat.primeFactors (f1 n), ((p : ℚ) / (2 * n + 1 : ℚ) + 2)⌋ - 2) ⌊∏ p ∈ Nat.primeFactors (f2 n), ((p : ℚ) / (2 * n + 1 : ℚ) + 2)⌋

end

end A087893.P12847462372228270237

namespace A087893

/-- `(floor(∏{p}[n+1, #/(2*n+1)+2])-2)%floor(∏{p}[n+1, #/(2*n+1)+2])` -/
def P12847462372228270237.Spec : Prop :=
  ∀ n, P12847462372228270237.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P888169596466169508

`30%A034444(n+1)`
-/

namespace A087893.P888169596466169508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 30 (A034444 (n + 1))

end

end A087893.P888169596466169508

namespace A087893

/-- `30%A034444(n+1)` -/
def P888169596466169508.Spec : Prop :=
  ∀ n, P888169596466169508.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P3089271332503266591

`and(30, A309307(n+1))`
-/

namespace A087893.P3089271332503266591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 30 (A309307 (n + 1))

end

end A087893.P3089271332503266591

namespace A087893

/-- `and(30, A309307(n+1))` -/
def P3089271332503266591.Spec : Prop :=
  ∀ n, P3089271332503266591.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P14582750218872883027

`A070824(∏{p}[1+n, #])`
-/

namespace A087893.P14582750218872883027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087893.P14582750218872883027

namespace A087893

/-- `A070824(∏{p}[1+n, #])` -/
def P14582750218872883027.Spec : Prop :=
  ∀ n, P14582750218872883027.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P17585624536011288766

`A161840(∏{p}[n+1, #])`
-/

namespace A087893.P17585624536011288766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161840 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087893.P17585624536011288766

namespace A087893

/-- `A161840(∏{p}[n+1, #])` -/
def P17585624536011288766.Spec : Prop :=
  ∀ n, P17585624536011288766.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P5510213909186262728

`A200213(∏{p}[n+1, #])`
-/

namespace A087893.P5510213909186262728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200213 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087893.P5510213909186262728

namespace A087893

/-- `A200213(∏{p}[n+1, #])` -/
def P5510213909186262728.Spec : Prop :=
  ∀ n, P5510213909186262728.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P425164089073105260

`A304650(∏{p}[n+1, #])`
-/

namespace A087893.P425164089073105260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304650 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A087893.P425164089073105260

namespace A087893

/-- `A304650(∏{p}[n+1, #])` -/
def P425164089073105260.Spec : Prop :=
  ∀ n, P425164089073105260.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P979726032014510069

`and(-2, A304326(n+1))`
-/

namespace A087893.P979726032014510069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A304326 (n + 1))

end

end A087893.P979726032014510069

namespace A087893

/-- `and(-2, A304326(n+1))` -/
def P979726032014510069.Spec : Prop :=
  ∀ n, P979726032014510069.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P8459820915231500544

`2*(A007875(n+1)-1)`
-/

namespace A087893.P8459820915231500544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007875 (n + 1) - 1)

end

end A087893.P8459820915231500544

namespace A087893

/-- `2*(A007875(n+1)-1)` -/
def P8459820915231500544.Spec : Prop :=
  ∀ n, P8459820915231500544.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P17556791704048864799

`2^(A297155(n+1)+1)-2`
-/

namespace A087893.P17556791704048864799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A297155 (n + 1) + 1 : ℤ) - 2

end

end A087893.P17556791704048864799

namespace A087893

/-- `2^(A297155(n+1)+1)-2` -/
def P17556791704048864799.Spec : Prop :=
  ∀ n, P17556791704048864799.a n = (A087893 (n + 1) : ℚ)

end A087893

/-! ## A087893.P2890516644326164926

`A000005(∏{p}[n+1, #]+floor(acot(n)))-2`
-/

namespace A087893.P2890516644326164926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) + ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat - 2

end

end A087893.P2890516644326164926

namespace A087893

/-- `A000005(∏{p}[n+1, #]+floor(acot(n)))-2` -/
def P2890516644326164926.Spec : Prop :=
  ∀ n, P2890516644326164926.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P7813074037987649188

`A048050(A034444(n+1))`
-/

namespace A087893.P7813074037987649188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048050 (A034444 (n + 1)).toNat

end

end A087893.P7813074037987649188

namespace A087893

/-- `A048050(A034444(n+1))` -/
def P7813074037987649188.Spec : Prop :=
  ∀ n, P7813074037987649188.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P7260800047711467886

`A052928(A304326(n+1))`
-/

namespace A087893.P7260800047711467886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (A304326 (n + 1)).toNat

end

end A087893.P7260800047711467886

namespace A087893

/-- `A052928(A304326(n+1))` -/
def P7260800047711467886.Spec : Prop :=
  ∀ n, P7260800047711467886.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P11951716960798660324

`A000203(A007875(n+1))-1`
-/

namespace A087893.P11951716960798660324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A007875 (n + 1)).toNat - 1

end

end A087893.P11951716960798660324

namespace A087893

/-- `A000203(A007875(n+1))-1` -/
def P11951716960798660324.Spec : Prop :=
  ∀ n, P11951716960798660324.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P10324299718247576828

`A048146(2*A007875(n+1))`
-/

namespace A087893.P10324299718247576828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (2 * A007875 (n + 1)).toNat

end

end A087893.P10324299718247576828

namespace A087893

/-- `A048146(2*A007875(n+1))` -/
def P10324299718247576828.Spec : Prop :=
  ∀ n, P10324299718247576828.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P13974665946169661289

`2*A293227(A381639(n+1))`
-/

namespace A087893.P13974665946169661289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A293227 (A381639 (n + 1)).toNat

end

end A087893.P13974665946169661289

namespace A087893

/-- `2*A293227(A381639(n+1))` -/
def P13974665946169661289.Spec : Prop :=
  ∀ n, P13974665946169661289.a n = A087893 (n + 1)

end A087893

/-! ## A087893.P6259010852874358998

`A309307(n+1)+A057428(n)`
-/

namespace A087893.P6259010852874358998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309307 (n + 1) + A057428 n

end

end A087893.P6259010852874358998

namespace A087893

/-- `A309307(n+1)+A057428(n)` -/
def P6259010852874358998.Spec : Prop :=
  ∀ n, P6259010852874358998.a n = A087893 (n + 1)

end A087893

/-!
# A087894: Primes p such that 9^p - 8^p is composite.

The programs for A087894, there is no canonical definition to state claims against.
-/

/-! ## A087894.P14226160976187353016

`record[A328827(A274430(n+1)+A055087(n))]`
-/

namespace A087894.P14226160976187353016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328827 (A274430 (n + 1) + A055087 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087894.P14226160976187353016

/-! ## A087894.P8619736162398711359

`p?[a(n-1)+2-A103582(a(n-1))]` with `a(0)=1`
-/

namespace A087894.P8619736162398711359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2 - A103582 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087894.P8619736162398711359

/-! ## A087894.P16032293888415261147

`p?[A256654(A000267(n))+A118759(n)]`
-/

namespace A087894.P16032293888415261147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256654 (A000267 n).toNat + A118759 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087894.P16032293888415261147

/-! ## A087894.P13328080854091332238

`p?[A109289(n+1)-A014963(A109312(n+1))]`
-/

namespace A087894.P13328080854091332238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109289 (n + 1) - A014963 (A109312 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087894.P13328080854091332238

/-! ## A087894.P5675139622019025346

`eq[A040001(A128710(n)), A328324(n)]`
-/

namespace A087894.P5675139622019025346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A128710 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328324 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087894.P5675139622019025346

/-!
# A087895: Primes p such that 10^p - 9^p is composite.

The programs for A087895, there is no canonical definition to state claims against.
-/

/-! ## A087895.P10393547229667598813

`A000040(lt[A073636(n+1), A116537(3*n+2)])`
-/

namespace A087895.P10393547229667598813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116537 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A087895.P10393547229667598813

/-! ## A087895.P1047391378730417032

`A000040(lt[A197529(3*n+2), A324375(n)])`
-/

namespace A087895.P1047391378730417032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197529 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A087895.P1047391378730417032

/-! ## A087895.P11056076678638203838

`A000040(lt[A286594(n+3), A301373(n+1)])`
-/

namespace A087895.P11056076678638203838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286594 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301373 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A087895.P11056076678638203838

/-! ## A087895.P7898369528629505511

`A139637(A106120(n+2))`
-/

namespace A087895.P7898369528629505511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139637 (A106120 (n + 2)).toNat

end

end A087895.P7898369528629505511

/-!
# A087897: Number of partitions of n into odd parts greater than 1.

The programs for A087897, there is no canonical definition to state claims against.
-/

/-! ## A087897.P8639012823756155756

`abs(∑[A378972(abs(n-2))])`
-/

namespace A087897.P8639012823756155756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378972 |(n : ℤ) - 2|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A087897.P8639012823756155756

/-! ## A087897.P2755506214472200226

`abs(Δ[A000009(abs(2-n)+1)])`
-/

namespace A087897.P2755506214472200226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (|2 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A087897.P2755506214472200226

/-! ## A087897.P5393536272222048784

`A025147(n)-A096765(A028310(n)-1)`
-/

namespace A087897.P5393536272222048784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025147 n - A096765 (A028310 n - 1).toNat

end

end A087897.P5393536272222048784

/-! ## A087897.P9478990254711016330

`Δ[A000009(abs(1-n))-A057428(n)]`
-/

namespace A087897.P9478990254711016330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 |1 - (n : ℤ)|.toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P9478990254711016330

/-! ## A087897.P1477271510934263112

`Δ[A096765(A004273(n)-n)+A096765(n)]`
-/

namespace A087897.P1477271510934263112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096765 (A004273 n - (n : ℤ)).toNat + A096765 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P1477271510934263112

/-! ## A087897.P13645102921362322291

`2*A000009(n)-A052816(n)`
-/

namespace A087897.P13645102921362322291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000009 n - A052816 n

end

end A087897.P13645102921362322291

/-! ## A087897.P7160279188436631721

`Δ[A052816(n)-A000009(n)]`
-/

namespace A087897.P7160279188436631721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052816 n - A000009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P7160279188436631721

/-! ## A087897.P3668085653628907327

`A238779(n+2)+A000009(n)-A025065(n)`
-/

namespace A087897.P3668085653628907327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238779 (n + 2) + A000009 n - A025065 n

end

end A087897.P3668085653628907327

/-! ## A087897.P17920550750212312872

`A238786(n+3)-A238785(n+3)`
-/

namespace A087897.P17920550750212312872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238786 (n + 3) - A238785 (n + 3)

end

end A087897.P17920550750212312872

/-! ## A087897.P14782049612705955630

`Δ[A035457(xor(1, A004273(n)))]`
-/

namespace A087897.P14782049612705955630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (Int.xor 1 (A004273 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P14782049612705955630

/-! ## A087897.P4775567183321470402

`Δ[A035457(A004442(A004273(n)))]`
-/

namespace A087897.P4775567183321470402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (A004442 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P4775567183321470402

/-! ## A087897.P3788291746038532115

`Δ[A035457(A016813(n)-A062545(n))]`
-/

namespace A087897.P3788291746038532115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (A016813 n - A062545 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P3788291746038532115

/-! ## A087897.P12276223236925940592

`Δ[A264403(abs(1-∑[n]))]`
-/

namespace A087897.P12276223236925940592
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264403 |1 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087897.P12276223236925940592

/-! ## A087897.P914011160495857957

`A116663(∑[n])`
-/

namespace A087897.P914011160495857957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116663 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087897.P914011160495857957

/-!
# A087898: Choose a(n) so that 2*3*5*13*...*a(n) - 1 is prime; a(n) is prime; and a(n) > a(n-1).

The programs for A087898, there is no canonical definition to state claims against.
-/

/-! ## A087898.P3742050178720302677

`p?[∑[gcd(n, A121648(n))]]`
-/

namespace A087898.P3742050178720302677
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A121648 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A087898.P3742050178720302677

/-! ## A087898.P2670797891895950576

`p?[A274430(n+1)-45]`
-/

namespace A087898.P2670797891895950576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274430 (n + 1) - 45

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087898.P2670797891895950576

/-! ## A087898.P4908464666464156279

`p?[A113619(A348440(n+1))]`
-/

namespace A087898.P4908464666464156279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113619 (A348440 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087898.P4908464666464156279

/-! ## A087898.P3050414874397045450

`A000040(∑[A195766(n+1)%5])`
-/

namespace A087898.P3050414874397045450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195766 (n + 1)) 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A087898.P3050414874397045450

/-!
# A087899: Primes associated with A087898.

The programs for A087899, there is no canonical definition to state claims against.
-/

/-! ## A087899.P7223494736394901970

`p?[∏[A087898(n+1)]-1]`
-/

namespace A087899.P7223494736394901970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087898 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087899.P7223494736394901970

